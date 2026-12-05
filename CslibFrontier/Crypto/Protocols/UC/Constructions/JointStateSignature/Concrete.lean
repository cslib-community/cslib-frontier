/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Realize

/-!
# Concrete Zero-Error Security Bounds for Joint-State Signatures

Packages the exact distributional identities `eval_exec_jucSig_eq` and `jucSig_close` for
Canetti–Rabin joint-state signatures (`jucSigProtocol m` vs
`(fsig.multiSession (Fin m)).toProtocol`, [CanettiRabin2003]) into `Game.IndistinguishableWithin`
statements over arbitrary concrete resource predicates, including `Game.WithinTime encBool` on
closed executions and `Computational.Profile.Tests` on admissible adversaries
`JucSigAdversaryAdmissible`.

No hardness assumption is used: real and ideal executions agree identically (`ε = 0`) for every
session count `m`, corruption set `C`, adversary `A`, environment `Z`, and auxiliary sampler `draw`.

## Main results

* `Cslib.Crypto.Protocols.UC.jucSig_dummy_indistinguishableWithin`: zero-error concrete
  `Game.IndistinguishableWithin` bound against the dummy adversary and `jucSigSim m` over any
  resource predicate.
* `Cslib.Crypto.Protocols.UC.jucSig_indistinguishableWithin`: zero-error concrete
  `Game.IndistinguishableWithin` bound for an arbitrary adversary `A` and `compSim (jucSigSim m) A`
  over any resource predicate.
* `Cslib.Crypto.Protocols.UC.jucSig_withinTime_indistinguishableWithin`: zero-error concrete
  `(Game.WithinTime encBool, 0)` bound on empty-auxiliary UC runs.
* `Cslib.Crypto.Protocols.UC.jucSig_tests_indistinguishableWithin`: zero-error concrete
  `Game.IndistinguishableWithin` bound over `(jucSigSource m control).Tests` and its recovery of
  `Computational.Close`.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open scoped NNReal

/-- Zero-error concrete `Game.IndistinguishableWithin` bound for `jucSigProtocol m` with the dummy
adversary against `(fsig.multiSession (Fin m)).toProtocol` with simulator `jucSigSim m`, holding for
every static corruption set `C`, auxiliary-input sampler `draw`, and arbitrary environment resource
predicate `Within`. -/
theorem jucSig_dummy_indistinguishableWithin (m : ℕ) (C : Finset (Fin 2))
    (draw : Computational.Sampler) {Resource : Type*}
    (Within : ℕ → Resource →
      Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled
        (exec (jucSigProtocol m) (dummyAdversary 2 _ _) C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) C Z) draw κ)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  simp only [Computational.sampled, eval_exec_jucSig_eq, Game.advantage_self, le_rfl]

/-- Zero-error concrete `Game.IndistinguishableWithin` bound for `jucSigProtocol m` with an
arbitrary adversary `A` against `(fsig.multiSession (Fin m)).toProtocol` with simulator
`compSim (jucSigSim m) A`, holding for every `m`, corruption set `C`, sampler `draw`, and
resource predicate `Within`. -/
theorem jucSig_indistinguishableWithin (m : ℕ) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (C : Finset (Fin 2)) (draw : Computational.Sampler) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R →
      Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (jucSigProtocol m) A C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z) draw κ)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  have heq : (Computational.sampled (exec (jucSigProtocol m) A C Z) draw κ) =
      Computational.sampled
        (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z) draw κ := by
    simp only [Computational.sampled]
    refine congrArg _ (funext fun z => ?_)
    exact (congrArg ProbComp.eval (exec_eq_exec_dummy _ A C Z κ z)).trans
      ((eval_exec_jucSig_eq m C (absorbAdversary C A Z) κ z).trans
        (congrArg ProbComp.eval (exec_compSim _ (jucSigSim m) A C Z κ z)).symm)
  dsimp only
  rw [heq, Game.advantage_self]

/-- Zero-error `(Game.WithinTime encBool, 0)` bound on empty-auxiliary closed UC executions of
`jucSigProtocol m` vs `(fsig.multiSession (Fin m)).toProtocol`. -/
theorem jucSig_withinTime_indistinguishableWithin (m : ℕ) {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (jucSigProtocol m) A C Z κ []).eval)
      (fun Z κ =>
        (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z κ []).eval)
      (fun κ t Z => Game.WithinTime encBool κ t (exec (jucSigProtocol m) A C Z))
      (fun _ _ => 0) := by
  simpa [Computational.sampled] using
    jucSig_indistinguishableWithin m A C (fun _ => pure [])
      (fun κ (t : ℕ) Z => Game.WithinTime encBool κ t (exec (jucSigProtocol m) A C Z))

/-- Zero-error concrete `Game.IndistinguishableWithin` bound specialized to testers accepted by
`(jucSigSource m control).Tests (jucPartyPort m) control A C` (`m ≥ 1`), recovering
`Computational.Close` directly from concrete `0`-error indistinguishability. -/
theorem jucSig_tests_indistinguishableWithin (m : ℕ) [NeZero m] {Q R : Type}
    (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (C : Finset (Fin 2)) (draw : Computational.Sampler) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (jucSigProtocol m) A C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z) draw κ)
      (fun _ (_ : Unit) Z =>
        (jucSigSource m control).Tests (jucPartyPort m) control A C Z)
      (fun _ _ => 0) :=
  jucSig_indistinguishableWithin m A C draw _

end Cslib.Crypto.Protocols.UC
