/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.IP.Repetition
import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification
import CslibFrontier.Crypto.Computational.ZeroKnowledge.AuxClock
import CslibFrontier.Tactic.PPT

/-! Tests for Naor's bit commitment scheme and the Goldreich–Micali–Wigderson
computational zero-knowledge interactive proof system for `NP`. -/

namespace CslibFrontierTests.Crypto.ZeroKnowledge

open Cslib Cslib.Crypto Cslib.Complexity Cslib.Probability Cslib.Logic.PL Turing.MultiTapeTM

/-- Unconditional non-vacuity instance of `ZKProof` for the empty language `∅`, with soundness
`1 / 3`. -/
noncomputable def emptyZKProof : ZKProof encBits (∅ : Set (List Bool)) (fun _ => 1 / 3) where
  verifier _ _ := pure false
  prover _ _ _ :=
    { State := GMW.TwoRoundState
      init := .init
      respond := fun q s => PMF.pure (GMW.twoRoundStep (fun _ => []) (fun _ => []) q.2 s) }
  isWitness _ _ := false
  polyTime_isWitness := by fun_prop
  mem_iff_exists_witness a := by simp
  isOraclePPT_verifier := by fun_prop
  interact _ _ _ prog :=
    Prod.fst <$> GMW.runTwoRound (fun _ => []) (fun _ => []) prog .init
  eval_interact _ _ _ prog :=
    (ProbComp.eval_map _ _).trans
      (congrArg (PMF.map Prod.fst)
        (GMW.eval_runTwoRound (fun _ => []) (fun _ => []) prog .init))
  isPPT_interact {Vstar} hV := by
    have hrun := GMW.isPPTOn_runTwoRound hV
      (input := encProd encUnary (encProd encBits (encProd encBits encBits)))
      (prepare := fun p : ℕ × List Bool × List Bool × List Bool => (p.1, p.2.1, p.2.2.2))
      (reply1 := fun _ => []) (reply2 := fun _ => []) (bound := fun _ => 0)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    exact hrun.map (by fun_prop)
  complete _ _ _ hw := Bool.noConfusion hw
  sound _ _ _ P := by simp [acceptProb, Prover.run]
  zero_knowledge {_} _ :=
    ⟨fun _ _ _ => pure [], by ppt, fun _ _ _ _ _ _ hw => Bool.noConfusion (hw 0)⟩

/-- Unconditional instance of `ZKProof` for the full language `Set.univ`, in which
every witness is valid. The verifier always accepts, the prover sends empty replies, and the
simulator runs `Vstar` against that same silent prover, so the zero-knowledge quantifiers range over
satisfiable witness families. -/
noncomputable def univZKProof : ZKProof encBits (Set.univ : Set (List Bool)) (fun _ => 1 / 3) where
  verifier _ _ := pure true
  prover _ _ _ :=
    { State := GMW.TwoRoundState
      init := .init
      respond := fun q s => PMF.pure (GMW.twoRoundStep (fun _ => []) (fun _ => []) q.2 s) }
  isWitness _ _ := true
  polyTime_isWitness := by fun_prop
  mem_iff_exists_witness a := by simp
  isOraclePPT_verifier := by fun_prop
  interact _ _ _ prog :=
    Prod.fst <$> GMW.runTwoRound (fun _ => []) (fun _ => []) prog .init
  eval_interact _ _ _ prog :=
    (ProbComp.eval_map _ _).trans
      (congrArg (PMF.map Prod.fst)
        (GMW.eval_runTwoRound (fun _ => []) (fun _ => []) prog .init))
  isPPT_interact {Vstar} hV := by
    have hrun := GMW.isPPTOn_runTwoRound hV
      (input := encProd encUnary (encProd encBits (encProd encBits encBits)))
      (prepare := fun p : ℕ × List Bool × List Bool × List Bool => (p.1, p.2.1, p.2.2.2))
      (reply1 := fun _ => []) (reply2 := fun _ => []) (bound := fun _ => 0)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    exact hrun.map (by fun_prop)
  complete _ _ _ _ := by simp [acceptProb, Prover.run]
  sound _ _ ha := absurd (Set.mem_univ _) ha
  zero_knowledge {Vstar} hV := by
    refine ⟨fun n a z => Prod.fst <$>
      GMW.runTwoRound (fun _ => []) (fun _ => []) (Vstar n a z) .init,
      ?_, fun _ _ _ _ _ _ _ => ?_⟩
    · have hrun := GMW.isPPTOn_runTwoRound hV
        (input := encProd encUnary (encProd encBits encBits))
        (prepare := fun p : ℕ × List Bool × List Bool => p)
        (reply1 := fun _ => []) (reply2 := fun _ => []) (bound := fun _ => 0)
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      exact hrun.map (by fun_prop)
    · convert ComputationallyIndistinguishable.refl _ using 2 with n
      exact (ProbComp.eval_map _ _).trans
        (congrArg (PMF.map Prod.fst)
          (GMW.eval_runTwoRound (fun _ => []) (fun _ => []) _ .init))

/-- Unconditional general auxiliary-input zero-knowledge for `univZKProof` across all
arbitrary polynomially bounded valid instance, witness, and auxiliary-input families. -/
theorem univZKProof_auxiliaryInputZeroKnowledge :
    univZKProof.AuxiliaryInputZeroKnowledge := by
  intro Vstar hV
  refine ⟨fun n a z => Prod.fst <$>
    GMW.runTwoRound (fun _ => []) (fun _ => []) (Vstar n a z) .init,
    ?_, fun a w z _ _ _ _ _ _ _ _ => ?_⟩
  · have hrun := GMW.isPPTOn_runTwoRound hV
      (input := encProd encUnary (encProd encBits encBits))
      (prepare := fun p : ℕ × List Bool × List Bool => p)
      (reply1 := fun _ => []) (reply2 := fun _ => []) (bound := fun _ => 0)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    exact hrun.map (by fun_prop)
  · convert negligible_zero using 2 with n
    have heq :
        ProbComp.eval (Prod.fst <$> GMW.runTwoRound (fun _ => []) (fun _ => [])
          (Vstar n (a n) (z n)) .init) =
        ((univZKProof.prover n (a n) (w n)).run (Vstar n (a n) (z n))
          (univZKProof.prover n (a n) (w n)).init).map Prod.fst :=
      (ProbComp.eval_map _ _).trans
        (congrArg (PMF.map Prod.fst)
          (GMW.eval_runTwoRound (fun _ => []) (fun _ => []) _ .init))
    rw [heq, Game.advantage_self]

-- Concrete satisfiable/unsatisfiable 3CNF boundary checks.
private def satFormula : CNF ℕ := [[(0, true), (1, false)]]

example : ThreeSAT.verifier (satFormula, [true, false]) = true := by
  decide

example : ([] :: [] : CNF ℕ) ∉ ThreeSAT := by
  rintro ⟨_, τ, hτ⟩
  cases hτ

-- Sequentially repeating `emptyZKProof`'s verifier `n + 1` times yields a `ZKProof`
-- with soundness `(1 / 3) ^ (n + 1)` and `NegligibleSoundness`.
private noncomputable def amplifiedEmptyZKProof :
    ZKProof encBits (∅ : Set (List Bool)) (fun n => (1 / 3 : ENNReal) ^ (n + 1)) where
  verifier n a := sequentialRepeat (n + 1) (emptyZKProof.verifier n a)
  prover := emptyZKProof.prover
  isWitness := emptyZKProof.isWitness
  polyTime_isWitness := emptyZKProof.polyTime_isWitness
  mem_iff_exists_witness := emptyZKProof.mem_iff_exists_witness
  isOraclePPT_verifier :=
    emptyZKProof.isOraclePPT_verifier.sequentialRepeat_count (by fun_prop)
  interact := emptyZKProof.interact
  eval_interact := emptyZKProof.eval_interact
  isPPT_interact := emptyZKProof.isPPT_interact
  complete _ _ _ hw := Bool.noConfusion hw
  sound n a ha P :=
    acceptProb_sequentialRepeat_le (emptyZKProof.sound n a ha) (n + 1) P
  zero_knowledge := emptyZKProof.zero_knowledge

example : amplifiedEmptyZKProof.NegligibleSoundness :=
  amplifiedEmptyZKProof.negligibleSoundness_one_third_pow (fun n => Nat.le_succ n)

-- Negative guard: constant `1 / 3` soundness is not `NegligibleSoundness`.
example : ¬ univZKProof.NegligibleSoundness := by
  intro h
  refine not_negligible_const (c := ((1 / 3 : ENNReal).toNNReal)) ?_ h.2
  rw [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat]
  norm_num

end CslibFrontierTests.Crypto.ZeroKnowledge
