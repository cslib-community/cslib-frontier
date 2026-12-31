/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.DirectSumInfo
public import CslibFrontier.Computability.Communication.Protocol.RoundLaw

/-!
# Message sampling for finite-private protocols

A finite-private protocol can group consecutive bits of one speaker into a message, then sample
each message with the sender's posterior seed law. The resulting run has the same joint law of
sent bits and output. Recording the bits instead of the native leaf number leaves the internal
information cost unchanged.

This is a fixed-public-choice step toward the message-tree model of Braverman and Rao,
arXiv:1106.3595v1, §3.2 and Definitions 3.9–3.10. It does not construct private seed tables
from an arbitrary source protocol or transport the public coin.
-/

public section

namespace Cslib.Communication.FinitePrivateProtocol

universe u w

variable {X Y : Type u} {Z : Type w}

/-- Group the messages of a finite-private protocol and sample them at their respective turns.
An initial empty Alice turn and empty trailing turns are allowed. The bit bound is structural:
the law of the length of the actual transcript is preserved even if some branches are unreachable.
The transcript alphabet for the information comparison consists of all native leaf words. -/
theorem exists_roundSampling [Finite X] [Finite Y] (P : FinitePrivateProtocol X Y Z) :
    ∃ Q : AlternatingProtocol (X × Fin P.aliceCoins) (Y × Fin P.bobCoins) Z (P.proto.depth + 1),
      let sample : X → Y → PMF (List Bool × Z) := Q.sampleRounds P.rhoA P.rhoB
      Q.comm ≤ P.proto.depth ∧ Q.ConstantOutputs ∧
      (∀ x y, sample x y =
        P.rhoA.bind fun a => P.rhoB.map fun b =>
          (P.proto.sentBits (x, a) (y, b), P.proto.run (x, a) (y, b))) ∧
      ∀ μ : PMF (X × Y), ∃ law : PMF (X × Y × Set.range P.proto.leafWord),
        (law.map fun (x, y, w) => (x, y, w.val)) =
          (μ.bind fun xy => (sample xy.1 xy.2).map fun wz => (xy.1, xy.2, wz.1)) ∧
        Communication.internalInfoCost law =
          Communication.internalInfoCost (P.transcriptLaw μ) := by
  obtain ⟨Q, hc, hfixed, hrun⟩ :=
    AlternatingProtocol.exists_ofProtocol_preserving_word P.proto.depth P.proto le_rfl
  have hlaw (x : X) (y : Y) : Q.sampleRounds P.rhoA P.rhoB x y =
      P.rhoA.bind fun a => P.rhoB.map fun b =>
        (P.proto.sentBits (x, a) (y, b), P.proto.run (x, a) (y, b)) := by
    rw [Q.sampleRounds_eq_seeded]
    exact congrArg P.rhoA.bind (funext fun a => congrArg P.rhoB.map
      (funext fun b => Prod.ext (hrun (x, a) (y, b)).2 (hrun (x, a) (y, b)).1))
  refine ⟨Q, hc, hfixed, hlaw, fun μ => ⟨_, ?_, P.internalInfoCost_map_leafWord μ⟩⟩
  simp only [inputLaw_eq, hlaw, PMF.map_comp, PMF.map_bind, Function.comp_def, Protocol.sentBits,
    Set.subtypeVal_rangeFactorization]

end Cslib.Communication.FinitePrivateProtocol
