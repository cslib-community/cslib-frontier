/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString

/-!
# Concrete Zero-Error UC Security for the One-Time-Pad Secure Channel

Provides concrete `Game.IndistinguishableWithin` bounds (`Game.WithinQueries`, concrete
`ComputesOracleInTimeOn` + `Game.WithinQueries`, and arbitrary resource predicates), concrete
simulator query overhead (`p.eval κ + 6`), and zero-error `RealizesWithin` theorems for
`compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol` realizing `fsmt P.msgDom`
(`#11047`, `#8377`, `#6043`, `#4088`), built additively on top of
`CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security` and
`CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates` with zero edits to
existing UC modules.

## Main results

* `Cslib.Crypto.Protocols.UC.pad_dummy_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.UC.pad_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.UC.pad_clean_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.UC.pad_sampled_advantage_eq_zero`: exact `0` distinguishing advantage
  across all adversaries, corruption sets, environments, and auxiliary-input samplers.
* `Cslib.Crypto.Protocols.UC.pad_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.pad_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.pad_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.UC.pad_indistinguishableWithin_timeAndQueries`: concrete `0`-error
  `Game.IndistinguishableWithin` bounds.
* `Cslib.Crypto.Protocols.UC.padSim_isBounded_of_ctGen`,
  `Cslib.Crypto.Protocols.UC.pad_realizesWithin_of_concrete`: concrete simulator call bound
  `p.eval κ + 6` and zero-error `RealizesWithin` theorem.
* `Cslib.Crypto.Protocols.UC.xorPad_indistinguishableWithin_timeAndQueries`,
  `Cslib.Crypto.Protocols.UC.xorPad_realizesWithin`: instantiations for `PadScheme.xor`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Exact zero-advantage identities -/

/-- Exact `0` distinguishing advantage between `padProtocol P` over `fke` with `dummyAdversary` and
`fsmt P.msgDom` with `padSim P`. -/
theorem pad_dummy_advantage_eq_zero (P : PadScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) (κ : ℕ) (z : List Bool) :
    advantage (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol)
      (fsmt P.msgDom).toProtocol (dummyAdversary 2 _ _) (padSim P) C Z κ z = 0 := by
  rw [advantage, eval_exec_pad_eq, Game.advantage_self]

/-- Exact `0` distinguishing advantage for arbitrary adversary `A` with `compSim (padSim P) A`. -/
theorem pad_advantage_eq_zero (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) Q R) (κ : ℕ) (z : List Bool) :
    advantage (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol)
      (fsmt P.msgDom).toProtocol A (compSim (padSim P) A) C Z κ z = 0 := by
  rw [advantage_compSim]
  exact pad_dummy_advantage_eq_zero P C (absorbAdversary C A Z) κ z

/-- Exact `0` distinguishing advantage for arbitrary adversary `A` with the state-sanitized
uniform strict-PPT simulator `compSim (padSimClean P) A`. -/
theorem pad_clean_advantage_eq_zero (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) Q R) (κ : ℕ) (z : List Bool) :
    advantage (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol)
      (fsmt P.msgDom).toProtocol A (compSim (padSimClean P) A) C Z κ z = 0 := by
  rw [advantage, eval_exec_padProtocol_eq_padSimClean, Game.advantage_self]

/-- Exact `0` distinguishing advantage under arbitrary auxiliary-input sampler `draw`. -/
theorem pad_sampled_advantage_eq_zero (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) Q R)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      (Computational.sampled
        (exec (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) A C Z) draw κ)
      (Computational.sampled
        (exec (fsmt P.msgDom).toProtocol (compSim (padSimClean P) A) C Z) draw κ) = 0 := by
  have heq : Computational.sampled
        (exec (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) A C Z) draw κ =
      Computational.sampled
        (exec (fsmt P.msgDom).toProtocol (compSim (padSimClean P) A) C Z) draw κ := by
    unfold Computational.sampled
    congr 1
    funext z
    exact eval_exec_padProtocol_eq_padSimClean P A C Z κ z
  rw [heq, Game.advantage_self]

/-! ### Concrete `Game.IndistinguishableWithin` and simulator-bound theorems -/

/-- Unconditional concrete `0`-error `Game.IndistinguishableWithin` UC security for
`padProtocol P` with `dummyAdversary` under any resource predicate `Within`. -/
theorem pad_dummy_indistinguishableWithin (P : PadScheme) (C : Finset (Fin 2))
    {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 SmtInput (List Bool) PadRealQ PadRealR → Prop) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) κ =>
        (exec (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol)
          (dummyAdversary 2 _ _) C Z κ []).eval)
      (fun Z κ => (exec (fsmt P.msgDom).toProtocol (padSim P) C Z κ []).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => (pad_dummy_advantage_eq_zero P C Z κ []).le

/-- Unconditional concrete `0`-error `Game.IndistinguishableWithin` UC security for
`padProtocol P` and arbitrary adversary `A` (with `compSim (padSimClean P) A`) under any
resource predicate `Within`. -/
theorem pad_indistinguishableWithin (P : PadScheme) {Q R : Type} {Resource : Type*}
    (A : ExecAdversary 2 SmtInput (List Bool) (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2))
    (Within : ℕ → Resource → Environment 2 SmtInput (List Bool) Q R → Prop) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) Q R) κ =>
        (exec (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) A C Z κ []).eval)
      (fun Z κ => (exec (fsmt P.msgDom).toProtocol (compSim (padSimClean P) A) C Z κ []).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => (pad_clean_advantage_eq_zero P A C Z κ []).le

/-- Concrete `Game.WithinQueries` zero-error UC security for `padProtocol P`. -/
theorem pad_indistinguishableWithin_queries (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) Q R) κ =>
        (exec (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) A C Z κ []).eval)
      (fun Z κ => (exec (fsmt P.msgDom).toProtocol (compSim (padSimClean P) A) C Z κ []).eval)
      Game.WithinQueries (fun _ _ => 0) :=
  pad_indistinguishableWithin P A C Game.WithinQueries

/-- Concrete `(t, q)` `ComputesOracleInTimeOn` + `Game.WithinQueries` zero-error UC security for
`padProtocol P`. -/
theorem pad_indistinguishableWithin_timeAndQueries (P : PadScheme) {Q R : Type}
    (control : WordPort Q R)
    (A : ExecAdversary 2 SmtInput (List Bool) (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) Q R) κ =>
        (exec (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) A C Z κ []).eval)
      (fun Z κ => (exec (fsmt P.msgDom).toProtocol (compSim (padSimClean P) A) C Z κ []).eval)
      (fun κ (r : ℕ × ℕ) Z =>
        (∃ T : EnvParam → ℕ, ComputesOracleInTimeOn encEnvParam encBool T
          (fun e => ProbOracleComp.lowerWith (WordInterface.exec smtParty control)
            e.replyBound (Z e.secParam e.aux)) ∧ T ⟨κ, r.1, []⟩ ≤ r.1) ∧
        Game.WithinQueries κ r.2 Z)
      (fun _ _ => 0) :=
  pad_indistinguishableWithin P A C _

/-- Explicit concrete per-activation query bound `p.eval κ + 6` for `padSim P` whenever
`∀ κ', (P.ctGen κ').IsQueryBounded (p.eval κ')`. -/
theorem padSim_isBounded_of_ctGen (P : PadScheme) (p : Polynomial ℕ)
    (hct : ∀ κ', (P.ctGen κ').IsQueryBounded (p.eval κ')) (κ : ℕ) (C : Finset (Fin 2)) :
    (padSim P κ C).IsBounded (p.eval κ + 6) := by
  simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using padSim_polyBounded P p hct κ C

/-- Zero-error `RealizesWithin` certificate for `padProtocol P` over `fke` whenever
`∀ κ, (P.ctGen κ).IsQueryBounded (p.eval κ)`. -/
theorem pad_realizesWithin_of_concrete (P : PadScheme) (p : Polynomial ℕ)
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (p.eval κ)) :
    RealizesWithin (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) (fsmt P.msgDom)
      (compSimPoly (p + 6)) (fun _ _ _ => 0) := by
  have h : EmulatesDummyWithin (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol)
      (fsmt P.msgDom).toProtocol (p + 6) (fun _ _ => 0) :=
    ⟨padSim P, padSim_polyBounded P p hct, fun C Z _ _ κ z =>
      (pad_dummy_advantage_eq_zero P C Z κ z).le⟩
  exact h.emulatesWithin

/-! ### XOR pad specializations -/

/-- Concrete `(t, q)` `ComputesOracleInTimeOn` + `Game.WithinQueries` zero-error UC security for
`PadScheme.xor`. -/
theorem xorPad_indistinguishableWithin_timeAndQueries {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 SmtInput (List Bool) (PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
      (PadNetR ⊕ RoutedNetR (List Bool) (Bool × Bool)) Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun (Z : Environment 2 SmtInput (List Bool) Q R) κ =>
        (exec (compose (padProtocol .xor)
          (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol) A C Z κ []).eval)
      (fun Z κ =>
        (exec (fsmt PadScheme.xor.msgDom).toProtocol (compSim (padSimClean .xor) A) C Z κ []).eval)
      (fun κ (r : ℕ × ℕ) Z =>
        (∃ T : EnvParam → ℕ, ComputesOracleInTimeOn encEnvParam encBool T
          (fun e => ProbOracleComp.lowerWith (WordInterface.exec smtParty control)
            e.replyBound (Z e.secParam e.aux)) ∧ T ⟨κ, r.1, []⟩ ≤ r.1) ∧
        Game.WithinQueries κ r.2 Z)
      (fun _ _ => 0) :=
  pad_indistinguishableWithin_timeAndQueries .xor control A C

/-- Concrete `RealizesWithin` certificate for `PadScheme.xor` with simulator overhead
`compSimPoly (Polynomial.X + 6)` and zero error. -/
theorem xorPad_realizesWithin :
    RealizesWithin
      (compose (padProtocol .xor) (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
      (fsmt PadScheme.xor.msgDom) (compSimPoly (Polynomial.X + 6)) (fun _ _ _ => 0) :=
  pad_realizesWithin_of_concrete .xor Polynomial.X fun κ => by
    rw [Polynomial.eval_X]
    change (BitString.sampleList κ).IsQueryBounded κ
    simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) κ

end Cslib.Crypto.Protocols.UC
