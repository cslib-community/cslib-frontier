/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.Certificates

/-!
# Concrete Zero-Error UC Security for Receiver-Output Boolean AND

Provides concrete `Game.IndistinguishableWithin` bounds (`Game.WithinQueries`, concrete
`ComputesOracleInTimeOn` + `Game.WithinQueries`, and arbitrary resource predicates), explicit
`1`-call simulator bounds, zero-error `RealizesWithin`, and uniform strict-PPT
`Computational.EmulatesOn` for `compose ReceiverAnd.inOT (fot Bool).toProtocol` realizing
`ReceiverAnd.functionality` (`#11047`, `#8377`, `#6043`, `#4088`), built additively on top of
`CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd` and
`CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.Certificates` with zero edits to
existing UC modules.

## Main results

* `Cslib.Crypto.Protocols.UC.receiverAnd_dummy_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.UC.receiverAnd_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.UC.receiverAnd_sampled_advantage_eq_zero`: exact `0` distinguishing
  advantage across all adversaries, corruption sets, environments, and auxiliary-input samplers.
* `Cslib.Crypto.Protocols.UC.receiverAnd_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.receiverAnd_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.UC.receiverAnd_indistinguishableWithin_timeAndQueries`: concrete
  `0`-error `Game.IndistinguishableWithin` bounds.
* `Cslib.Crypto.Protocols.UC.receiverAnd_simulator_isBounded_one`,
  `Cslib.Crypto.Protocols.UC.receiverAnd_realizesWithin`: concrete `1`-call bound on
  `ReceiverAnd.simulator` and zero-error `RealizesWithin` realization.
* `Cslib.Crypto.Protocols.UC.receiverAnd_emulatesOn`: uniform strict-PPT `Computational.EmulatesOn`
  corollary from `ReceiverAnd.strictSimulation`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Exact zero-advantage identities -/

/-- Exact `0` distinguishing advantage for `ReceiverAnd` with the dummy adversary and
`ReceiverAnd.simulator`. -/
theorem receiverAnd_dummy_advantage_eq_zero (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) ReceiverAnd.NetQ ReceiverAnd.NetR)
    (κ : ℕ) (z : List Bool) :
    advantage (compose ReceiverAnd.inOT (fot Bool).toProtocol) ReceiverAnd.functionality.toProtocol
      (dummyAdversary 2 _ _) ReceiverAnd.simulator C Z κ z = 0 := by
  rw [advantage, ReceiverAnd.exec_inOT_eq, Game.advantage_self]

/-- Exact `0` distinguishing advantage for `ReceiverAnd` with an arbitrary adversary `A` and
`compSim ReceiverAnd.simulator A`. -/
theorem receiverAnd_advantage_eq_zero {Q R : Type}
    (A : Adversary 2 Q R ReceiverAnd.NetQ ReceiverAnd.NetR)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (compose ReceiverAnd.inOT (fot Bool).toProtocol) ReceiverAnd.functionality.toProtocol
      A (compSim ReceiverAnd.simulator A) C Z κ z = 0 := by
  rw [advantage_compSim]
  exact receiverAnd_dummy_advantage_eq_zero C (absorbAdversary C A Z) κ z

/-- Exact `0` distinguishing advantage under an arbitrary auxiliary-input sampler `draw`. -/
theorem receiverAnd_sampled_advantage_eq_zero {Q R : Type}
    (A : Adversary 2 Q R ReceiverAnd.NetQ ReceiverAnd.NetR)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      (Computational.sampled
        (exec (compose ReceiverAnd.inOT (fot Bool).toProtocol) A C Z) draw κ)
      (Computational.sampled
        (exec ReceiverAnd.functionality.toProtocol (compSim ReceiverAnd.simulator A) C Z)
        draw κ) = 0 := by
  have heq : Computational.sampled
        (exec (compose ReceiverAnd.inOT (fot Bool).toProtocol) A C Z) draw κ =
      Computational.sampled
        (exec ReceiverAnd.functionality.toProtocol (compSim ReceiverAnd.simulator A) C Z)
        draw κ := by
    unfold Computational.sampled
    congr 1
    funext z
    rw [exec_eq_exec_dummy (compose ReceiverAnd.inOT (fot Bool).toProtocol) A, exec_compSim,
      ReceiverAnd.exec_inOT_eq]
  rw [heq, Game.advantage_self]

/-! ### Concrete `Game.IndistinguishableWithin`, call-bounded, and computational bridges -/

/-- Unconditional concrete `0`-error `Game.IndistinguishableWithin` UC security for
`ReceiverAnd` under any resource predicate `Within`. -/
theorem receiverAnd_indistinguishableWithin {Q R : Type} {Resource : Type*}
    (A : Adversary 2 Q R ReceiverAnd.NetQ ReceiverAnd.NetR)
    (C : Finset (Fin 2))
    (Within : ℕ → Resource → Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R → Prop) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R) κ =>
        (exec (compose ReceiverAnd.inOT (fot Bool).toProtocol) A C Z κ []).eval)
      (fun Z κ =>
        (exec ReceiverAnd.functionality.toProtocol (compSim ReceiverAnd.simulator A) C Z κ []).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => (receiverAnd_advantage_eq_zero A C Z κ []).le

/-- Concrete `Game.WithinQueries` zero-error UC security for `ReceiverAnd`. -/
theorem receiverAnd_indistinguishableWithin_queries {Q R : Type}
    (A : Adversary 2 Q R ReceiverAnd.NetQ ReceiverAnd.NetR)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R) κ =>
        (exec (compose ReceiverAnd.inOT (fot Bool).toProtocol) A C Z κ []).eval)
      (fun Z κ =>
        (exec ReceiverAnd.functionality.toProtocol (compSim ReceiverAnd.simulator A) C Z κ []).eval)
      Game.WithinQueries (fun _ _ => 0) :=
  receiverAnd_indistinguishableWithin A C Game.WithinQueries

/-- Concrete `(t, q)` `ComputesOracleInTimeOn` + `Game.WithinQueries` zero-error UC security for
`ReceiverAnd`. -/
theorem receiverAnd_indistinguishableWithin_timeAndQueries {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool))) (control : WordPort Q R)
    (A : Adversary 2 Q R ReceiverAnd.NetQ ReceiverAnd.NetR)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R) κ =>
        (exec (compose ReceiverAnd.inOT (fot Bool).toProtocol) A C Z κ []).eval)
      (fun Z κ =>
        (exec ReceiverAnd.functionality.toProtocol (compSim ReceiverAnd.simulator A) C Z κ []).eval)
      (fun κ (r : ℕ × ℕ) Z =>
        (∃ T : EnvParam → ℕ, ComputesOracleInTimeOn encEnvParam encBool T
          (fun e => ProbOracleComp.lowerWith (WordInterface.exec party control)
            e.replyBound (Z e.secParam e.aux)) ∧ T ⟨κ, r.1, []⟩ ≤ r.1) ∧
        Game.WithinQueries κ r.2 Z)
      (fun _ _ => 0) :=
  receiverAnd_indistinguishableWithin A C _

/-- Explicit `1`-call per-activation bound on `ReceiverAnd.simulator`. -/
theorem receiverAnd_simulator_isBounded_one (κ : ℕ) (C : Finset (Fin 2)) :
    (ReceiverAnd.simulator κ C).IsBounded 1 := by
  simpa only [Polynomial.eval_one] using ReceiverAnd.simulator_polyBounded κ C

/-- Zero-error concrete `RealizesWithin` theorem for `ReceiverAnd` with overhead
`compSimPoly 1`. -/
theorem receiverAnd_realizesWithin :
    RealizesWithin (compose ReceiverAnd.inOT (fot Bool).toProtocol) ReceiverAnd.functionality
      (compSimPoly 1) (fun _ _ _ => 0) := by
  have h : EmulatesDummyWithin (compose ReceiverAnd.inOT (fot Bool).toProtocol)
      ReceiverAnd.functionality.toProtocol 1 (fun _ _ => 0) :=
    ⟨ReceiverAnd.simulator, ReceiverAnd.simulator_polyBounded, fun C Z _ _ κ z =>
      (receiverAnd_dummy_advantage_eq_zero C Z κ z).le⟩
  exact h.emulatesWithin

/-- Uniform strict-PPT `Computational.EmulatesOn` corollary for `ReceiverAnd` over arbitrary
certified word ports `party`, `ideal`, `real`, and `ctl`. -/
theorem receiverAnd_emulatesOn {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (ideal : WordPort (RoutedNetQ 2 (SFEInput Bool) OTBackdoor)
      (RoutedNetR (SFEOutput Bool) OTBackdoorReply))
    (real : WordPort ReceiverAnd.NetQ ReceiverAnd.NetR) (ctl : WordPort Q R) :
    Computational.EmulatesOn party ctl
      ⟨real, fun _ => True, fun _ _ _ => True⟩
      ⟨ideal, fun _ => True, fun _ _ _ => True⟩
      (compose ReceiverAnd.inOT (fot Bool).toProtocol) ReceiverAnd.functionality.toProtocol := by
  intro A hA
  obtain ⟨hsim, heq⟩ := ReceiverAnd.strictSimulation ideal real ctl hA.1
  exact ⟨compSim ReceiverAnd.simulator A, ⟨hsim, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C Z _ => Computational.Close.of_eval_eq fun κ z => congrArg ProbComp.eval (heq C Z κ z)⟩

end Cslib.Crypto.Protocols.UC
