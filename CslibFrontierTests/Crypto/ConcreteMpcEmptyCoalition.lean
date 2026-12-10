/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalitionConcrete
import Mathlib.Tactic.NormNum

/-!
# Checked concrete security tests for `Cslib.Crypto.Protocols.MPC.EmptyCoalitionConcrete`

Exercises zero-assumption concrete instantiations of every empty-coalition concrete transfer and
sharp separation theorem:
1. zero-cost `SimulatorFamily.empty`, `forgetViews` transfers across distinct resource types, and
   output-closeness reductions (including exact `0` and positive `1` statistical bounds),
2. concrete `wrongOutputFamily` `= 1` impossibility witnesses, and
3. concrete `leakyCorrectFamily` separations (`0` at `∅` vs `1 / 2` for `k = 1`, `3 / 4` for
   `k = 3`, `0` at the `k = 0` singleton boundary, and `1` against `leakyZeroSim`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcEmptyCoalition

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.ProbComp
open scoped ENNReal NNReal

/-! ### 1. Discharged encoding and setup fixtures -/

private noncomputable def unitSetup : ℕ → PMF Unit := fun _ => PMF.pure ()

private def unitEmb : Unit ↪ List Bool where
  toFun _ := []
  inj' _ _ _ := rfl

private def boolEmb : Bool ↪ List Bool where
  toFun b := [b]
  inj' _ _ h := (List.cons.inj h).1

private def finEmb (k : ℕ) : Fin (k + 1) ↪ List Bool where
  toFun a := List.replicate a.val true
  inj' a b h := Fin.ext (by simpa using congrArg List.length h)

private def finPairEmb (k : ℕ) : Fin (k + 1) × Fin (k + 1) ↪ List Bool :=
  (finProdFinEquiv (m := k + 1) (n := k + 1)).toEmbedding.trans
    ⟨fun a => List.replicate a.val true,
      fun a b h => Fin.ext (by simpa using congrArg List.length h)⟩

private def wrongOutputEncoding : wrongOutputFamily.Encoding where
  desc := unitEmb
  input :=
    { Rep := fun _ => Bool
      enc _ := boolEmb
      rep _ _ _ := Function.Embedding.refl _ }
  output :=
    { Rep := fun _ => Bool
      enc _ := boolEmb
      rep _ _ _ := Function.Embedding.refl _ }
  view :=
    { Rep := fun _ => Bool
      enc _ := boolEmb
      rep _ _ _ :=
        ⟨fun v => v.input, fun u v huv => by
          cases u; cases v
          congr 1⟩ }

private def leakyCorrectEncoding (k : ℕ) : (leakyCorrectFamily k).Encoding where
  desc := unitEmb
  input :=
    { Rep := fun _ => Fin (k + 1)
      enc _ := finEmb k
      rep _ _ _ := Function.Embedding.refl _ }
  output :=
    { Rep := fun _ => Fin (k + 1)
      enc _ := finEmb k
      rep _ _ _ := Function.Embedding.refl _ }
  view :=
    { Rep := fun _ => Fin (k + 1) × Fin (k + 1)
      enc _ := finPairEmb k
      rep _ d i := by
        cases d
        exact
          ⟨fun v => (v.input, if h : i = 1 then v.received.1 h else 0), fun u v huv => by
            dsimp only [leakyCorrectFamily] at u v ⊢
            cases u; cases v
            congr 1
            · exact (Prod.mk.inj huv).1
            · fin_cases i
              · exact Prod.ext (funext fun h => False.elim (by simp at h))
                  (Subsingleton.elim _ _)
              · exact Prod.ext (funext fun _ => by simpa using (Prod.mk.inj huv).2)
                  (Subsingleton.elim _ _)⟩ }

private theorem leakyZero_game_eq (Z : Environment (leakyCorrectFamily 0) {1}) (n : ℕ) :
    (leakyCorrectFamily 0).realGame unitSetup {1} Z n =
      (leakyCorrectFamily 0).idealGame unitSetup {1} (leakyZeroSim 0) Z n := by
  simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame, PMF.monad_bind_eq_bind]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  cases d
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  have hreal :
      ((leakyCorrectFamily 0).protocol n ()).realJoint
          ((leakyCorrectFamily 0).world n ()) {1} c.inputs =
        PMF.pure
          (fun _ : ({1} : Finset (Fin 2)) =>
            ⟨(0 : Fin 1), (), (fun _ => (0 : Fin 1), ())⟩, fun _ => (0 : Fin 1)) := by
    rw [Protocol.realJoint, Protocol.evalWith_eq]
    simp only [leakyCorrectFamily, Steps.evalWith_message, Steps.evalWith_done,
      Protocol.outputOfView, Steps.outputAt, PMF.map_bind, PMF.pure_map]
    refine (congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure ?_)).trans
      (PMF.bind_const _ _)
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun _ => Fin.eq_zero _)
    obtain rfl := Finset.mem_singleton.mp hi
    simp only [Prod.map_apply, Finset.restrict, id_eq]
    congr 1
    · exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    · exact Prod.ext (funext fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm) rfl
  have hideal :
      ProbComp.eval
          (idealJoint ((leakyCorrectFamily 0).functionality n ()) {1} (leakyZeroSim 0 n ())
            c.inputs) =
        PMF.pure
          (fun _ : ({1} : Finset (Fin 2)) =>
            ⟨(0 : Fin 1), (), (fun _ => (0 : Fin 1), ())⟩, fun _ => (0 : Fin 1)) := by
    rw [eval_idealJoint]
    simp only [leakyCorrectFamily, Functionality.ofDeterministic, leakyZeroSim,
      ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
    refine congrArg PMF.pure
      (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun _ => Fin.eq_zero _))
    obtain rfl := Finset.mem_singleton.mp hi
    rfl
  rw [hreal, hideal]

private theorem leakyZero_indistinguishableWithin :
    Game.IndistinguishableWithin ((leakyCorrectFamily 0).realGame unitSetup {1})
      ((leakyCorrectFamily 0).idealGame unitSetup {1} (leakyZeroSim 0))
      (fun _ (_ : ℕ) _ => True) (fun _ _ => 0) := by
  intro n _ Z _
  rw [leakyZero_game_eq Z n, Game.advantage]
  exact le_of_eq (nnDist_self _)

/-! ### 2. Concrete empty-coalition lifts and `forgetViews` transfers -/

example (n : ℕ) (xI : (i : (∅ : Finset (Fin 2))) → Bool)
    (yI : (i : (∅ : Finset (Fin 2))) → Bool) :
    OracleComp.IsCostBounded (fun _ => 1)
      (SimulatorFamily.empty wrongOutputFamily n () xI yI) 0 :=
  isCostBounded_emptySimulator wrongOutputFamily n () xI yI (fun _ => 1)

example (Z : Environment (leakyCorrectFamily 0) ∅) (n : ℕ) :
    Game.advantage ((leakyCorrectFamily 0).realGame unitSetup ∅ Z n)
        ((leakyCorrectFamily 0).idealGame unitSetup ∅
          (SimulatorFamily.empty (leakyCorrectFamily 0)) Z n) =
      Game.advantage ((leakyCorrectFamily 0).realGame unitSetup {1} (Z.forgetViews {1}) n)
        ((leakyCorrectFamily 0).idealGame unitSetup {1} (leakyZeroSim 0) (Z.forgetViews {1}) n) :=
  ProtocolFamily.advantage_empty_eq_forgetViews unitSetup (leakyZeroSim 0) Z n

example (Z : Environment (leakyCorrectFamily 0) ∅) (n : ℕ) :
    CloseTo ((leakyCorrectFamily 0).realGame unitSetup ∅ Z n)
      ((leakyCorrectFamily 0).idealGame unitSetup ∅
        (SimulatorFamily.empty (leakyCorrectFamily 0)) Z n) 0 := by
  refine ProtocolFamily.closeTo_emptyGame_of_forgetViews (I := {1}) (S := leakyZeroSim 0) ?_
  rw [leakyZero_game_eq]
  exact CloseTo.refl _

example :
    Game.IndistinguishableWithin ((leakyCorrectFamily 0).realGame unitSetup ∅)
      ((leakyCorrectFamily 0).idealGame unitSetup ∅ (SimulatorFamily.empty (leakyCorrectFamily 0)))
      (fun _ (b : Bool) _ => b = true) (fun _ _ => 0) :=
  ProtocolFamily.indistinguishableWithin_empty_of_forgetViews
    (ResourceEmpty := Bool) (ResourceI := ℕ) (fun _ b => if b then 1 else 0)
    (fun _ _ _ _ => trivial) leakyZero_indistinguishableWithin

example :
    Game.IndistinguishableWithin ((leakyCorrectFamily 0).realGame unitSetup ∅)
      ((leakyCorrectFamily 0).idealGame unitSetup ∅ (SimulatorFamily.empty (leakyCorrectFamily 0)))
      (fun _ (b : Bool) _ => b = true) (fun _ _ => 0) :=
  ProtocolFamily.indistinguishableWithin_empty_of_forall
    (fun _ (b : Bool) _ => b = true) (fun n _ => n) leakyZero_indistinguishableWithin

example :
    (leakyCorrectFamily 0).SemiHonestWithin unitSetup ∅ (leakyCorrectEncoding 0)
      (fun _ (b : Bool) _ => b = true) (fun _ _ => 0) :=
  ProtocolFamily.semiHonestWithin_empty_of_forgetViews (leakyCorrectEncoding 0)
    (ResourceEmpty := Bool) (ResourceI := ℕ) (fun _ b => if b then 1 else 0)
    (fun _ _ _ _ => trivial) leakyZero_indistinguishableWithin

example :
    (leakyCorrectFamily 0).SemiHonestWithin unitSetup ∅ (leakyCorrectEncoding 0)
      (fun _ (b : Bool) _ => b = true) (fun _ _ => 0) :=
  ProtocolFamily.semiHonestWithin_empty_of_forall (leakyCorrectEncoding 0)
    (fun _ (b : Bool) _ => b = true) (fun n _ => n) leakyZero_indistinguishableWithin

/-! ### 3. Output-correctness equivalence instantiations -/

example (n : ℕ) (x : Fin 2 → Fin 3) :
    ((leakyCorrectFamily 2).protocol n ()).realJoint ((leakyCorrectFamily 2).world n ()) ∅ x =
      ((((leakyCorrectFamily 2).protocol n ()).realJoint
          ((leakyCorrectFamily 2).world n ()) ∅ x).map Prod.snd).map
        (fun out => (fun i => isEmptyElim i, out)) :=
  ProtocolFamily.realJoint_empty_eq_map_outputs ((leakyCorrectFamily 2).protocol n ())
    ((leakyCorrectFamily 2).world n ()) x

example (n : ℕ) (x : Fin 2 → Fin 3) :
    ProbComp.eval
        (idealJoint ((leakyCorrectFamily 2).functionality n ()) ∅
          (SimulatorFamily.empty (leakyCorrectFamily 2) n ()) x) =
      (ProbComp.eval ((leakyCorrectFamily 2).functionality n () x)).map
        (fun out => (fun i => isEmptyElim i, out)) :=
  ProtocolFamily.idealJoint_empty_eq_map_outputs ((leakyCorrectFamily 2).functionality n ())
    (SimulatorFamily.empty (leakyCorrectFamily 2) n ()) x

example (Z : Environment wrongOutputFamily ∅) (n : ℕ) :
    CloseTo (wrongOutputFamily.realGame unitSetup ∅ Z n)
      (wrongOutputFamily.idealGame unitSetup ∅ (SimulatorFamily.empty wrongOutputFamily) Z n) 1 :=
  ProtocolFamily.closeTo_emptyGame_of_output_closeTo (P := wrongOutputFamily) (setup := unitSetup)
    (fun _ _ => CloseTo.of_one_sub_mul_le fun _ => by simp) Z

example :
    wrongOutputFamily.SemiHonestWithin unitSetup ∅ wrongOutputEncoding
      (fun _ (_ : Unit) _ => True) (fun _ _ => 1) :=
  ProtocolFamily.semiHonestWithin_empty_of_output_closeTo (P := wrongOutputFamily) unitSetup
    wrongOutputEncoding (fun _ (_ : Unit) _ => True) (fun _ => 1)
    fun _ _ _ => CloseTo.of_one_sub_mul_le fun _ => by simp

example :
    (leakyCorrectFamily 2).SemiHonestWithin unitSetup ∅ (leakyCorrectEncoding 2)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ProtocolFamily.semiHonestWithin_empty_of_output_eq (P := leakyCorrectFamily 2) unitSetup
    (leakyCorrectEncoding 2) (fun _ (_ : Unit) _ => True) fun _ d x => by
      cases d
      rw [Protocol.realJoint, Protocol.evalWith_eq]
      simp only [leakyCorrectFamily, Steps.evalWith_message, Steps.evalWith_done,
        Protocol.outputOfView, Steps.outputAt, Functionality.ofDeterministic,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq] at x ⊢
      have hconst : (fun i : Fin 2 => if i = 0 then x i else 0) =
          (fun i : Fin 2 => if i = 0 then x 0 else 0) :=
        funext fun i => by split_ifs with hi <;> simp [hi]
      simp only [hconst, PMF.bind_const]

/-! ### 4. Sharp concrete impossibility and non-lifting separations -/

example (S : SimulatorFamily wrongOutputFamily ∅) (n : ℕ) :
    Game.advantage (wrongOutputFamily.realGame unitSetup ∅ wrongOutputEnv n)
      (wrongOutputFamily.idealGame unitSetup ∅ S wrongOutputEnv n) = 1 :=
  advantage_wrongOutputFamily_empty_eq_one unitSetup S n

example (S : SimulatorFamily wrongOutputFamily ∅) :
    ¬ Game.IndistinguishableWithin (wrongOutputFamily.realGame unitSetup ∅)
      (wrongOutputFamily.idealGame unitSetup ∅ S)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_wrongOutputFamily_empty_indistinguishableWithin_lt_one unitSetup S
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 () trivial (by norm_num)

example :
    ¬ wrongOutputFamily.SemiHonestWithin unitSetup ∅ wrongOutputEncoding
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_wrongOutputFamily_empty_semiHonestWithin_lt_one unitSetup wrongOutputEncoding
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 () trivial (by norm_num)

example :
    (leakyCorrectFamily 1).SemiHonestWithin unitSetup ∅ (leakyCorrectEncoding 1)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  leakyCorrectFamily_empty_semiHonestWithin_zero 1 unitSetup (leakyCorrectEncoding 1) _

example (n : ℕ) :
    (leakyCorrectFamily 1).realGame unitSetup {1} (leakyCorrectEnv 1) n = PMF.pure true :=
  realGame_leakyCorrectEnv_eq_pure_true 1 unitSetup n

example (S : SimulatorFamily (leakyCorrectFamily 1) {1}) (n : ℕ) :
    Game.succProbability ((leakyCorrectFamily 1).idealGame unitSetup {1} S (leakyCorrectEnv 1) n) =
      (1 / 2 : ℝ≥0) := by
  rw [idealGame_leakyCorrectEnv_succProbability]
  norm_num

example (S : SimulatorFamily (leakyCorrectFamily 1) {1}) (n : ℕ) :
    Game.advantage ((leakyCorrectFamily 1).realGame unitSetup {1} (leakyCorrectEnv 1) n)
      ((leakyCorrectFamily 1).idealGame unitSetup {1} S (leakyCorrectEnv 1) n) =
      (1 / 2 : ℝ≥0) := by
  rw [advantage_leakyCorrectEnv_eq]
  norm_num

example (S : SimulatorFamily (leakyCorrectFamily 1) {1}) :
    ¬ Game.IndistinguishableWithin ((leakyCorrectFamily 1).realGame unitSetup {1})
      ((leakyCorrectFamily 1).idealGame unitSetup {1} S)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0)) :=
  not_leakyCorrectFamily_indistinguishableWithin_lt 1 unitSetup S
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0)) 0 () trivial (by norm_num)

example :
    ¬ (leakyCorrectFamily 1).SemiHonestWithin unitSetup {1} (leakyCorrectEncoding 1)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0)) :=
  not_leakyCorrectFamily_semiHonestWithin_lt 1 unitSetup (leakyCorrectEncoding 1)
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0)) 0 () trivial (by norm_num)

example :
    (leakyCorrectFamily 3).SemiHonestWithin unitSetup ∅ (leakyCorrectEncoding 3)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ¬ (leakyCorrectFamily 3).SemiHonestWithin unitSetup {1} (leakyCorrectEncoding 3)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 / 3 : ℝ≥0)) :=
  ⟨leakyCorrectFamily_empty_semiHonestWithin_zero 3 unitSetup (leakyCorrectEncoding 3) _,
    not_leakyCorrectFamily_semiHonestWithin_lt 3 unitSetup (leakyCorrectEncoding 3)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2 / 3 : ℝ≥0)) 0 () trivial (by norm_num)⟩

example (S : SimulatorFamily (leakyCorrectFamily 0) {1}) (n : ℕ) :
    Game.advantage ((leakyCorrectFamily 0).realGame unitSetup {1} (leakyCorrectEnv 0) n)
      ((leakyCorrectFamily 0).idealGame unitSetup {1} S (leakyCorrectEnv 0) n) = 0 := by
  simpa using advantage_leakyCorrectEnv_eq 0 unitSetup S n

example (n : ℕ) :
    Game.advantage ((leakyCorrectFamily 1).realGame unitSetup {1} (leakyFixedEnv 1) n)
      ((leakyCorrectFamily 1).idealGame unitSetup {1} (leakyZeroSim 1) (leakyFixedEnv 1) n) = 1 :=
  advantage_leakyFixedEnv_zeroSim_eq_one (le_refl 1) unitSetup n

example :
    ¬ Game.IndistinguishableWithin ((leakyCorrectFamily 1).realGame unitSetup {1})
      ((leakyCorrectFamily 1).idealGame unitSetup {1} (leakyZeroSim 1))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_leakyCorrectFamily_fixed_indistinguishableWithin_lt_one (le_refl 1) unitSetup
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 () trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcreteMpcEmptyCoalition
