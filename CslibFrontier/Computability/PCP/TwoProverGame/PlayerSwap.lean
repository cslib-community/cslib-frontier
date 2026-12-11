/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.SchmidtReduction
import CslibFrontier.Probability.PMF.Map

/-!
# Exchanging the players in a tensor strategy

Exchange the question and answer alphabets in a two-prover game, and relate the answer
distribution of `QuantumStrategy.swap` to the original answer distribution with its two
outputs exchanged.
-/

public section

namespace Cslib.PCP

variable {X Y A B ι κ : Type*}

/-- Exchange the two players' questions, answers and positions in the verifier predicate. -/
@[expose] noncomputable def TwoProverGame.swap (G : TwoProverGame X Y A B) :
    TwoProverGame Y X B A where
  questions := G.questions.map Prod.swap
  accepts y x b a := G.accepts x y a b

namespace QuantumStrategy

variable [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The exchanged strategy returns the exchanged pair of answers with the same probability. -/
theorem answers_swap (S : QuantumStrategy X Y A B ι κ) (x : X) (y : Y) :
    S.swap.answers y x = (S.answers x y).map Prod.swap := by
  ext ⟨b, a⟩
  change S.swap.answers y x (b, a) = ((S.answers x y).map (Equiv.prodComm A B)) (b, a)
  rw [Cslib.Probability.PMF.map_equiv_apply]
  change S.swap.answers y x (b, a) = S.answers x y (a, b)
  rw [answers_apply, answers_apply, ← prob_eq, ← prob_eq, prob_swap]

end QuantumStrategy

end Cslib.PCP
