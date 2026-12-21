/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Computational.ZeroKnowledge.View
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Auxiliary-input computational zero knowledge

An interactive proof is computational zero knowledge when the output of every efficient
verifier interacting with the honest prover can be sampled, up to computational
indistinguishability, by an efficient simulator that never meets the prover. The honest prover
family is fixed before the deviating verifier is chosen. A deviating verifier reads the instance
and an auxiliary word, interacts with that prover, and outputs a word; this includes the verifier
that outputs its coins and the messages it received. For each such verifier, one strict
polynomial-time simulator reads only the instance and the auxiliary word, uniformly across all
polynomially bounded auxiliary word lengths.

The real and simulated outputs must be nonuniformly indistinguishable on the yes-instances. An
ensemble chooses at most one yes-instance and auxiliary word at each instance length, and lengths
without a chosen instance carry the same fixed output in both experiments. Quantifying over all
such choices bounds the distinguishing gap uniformly over the yes-instances of each length, also
for promise problems with no yes-instance at some lengths.

This module formalizes the library's stronger auxiliary-input computational zero-knowledge
requirement in the strict oracle-PPT model with polynomial advice, relative to
[Vadhan2006, Definition 2.12 (p. 1171), Definition 2.16, and Definition 2.18 with footnote 9
(p. 1173)]. Three model differences from [Vadhan2006] are explicit:

* **Simulator order and auxiliary-word length:** `HasSimulation` is the library's stronger
  simulation requirement: it chooses a single strict PPT simulator `S` per verifier `V` uniformly
  across all polynomial auxiliary-length bounds `p` (`∃ S, ∀ p`) and covers auxiliary words of
  length `z.length ≤ p.eval n`. By contrast, [Vadhan2006, Definition 2.18 and footnote 9, p. 1173]
  selects the simulator after both the verifier and the polynomial `p`, and quantifies over
  auxiliary words of exact length `p(n)`.
* **Nonuniform comparison:** the computational indistinguishability comparison of
  [Vadhan2006, Definition 2.12, p. 1171] is modeled in strict oracle-PPT with polynomial advice
  via `Cslib.Crypto.NonuniformlyIndistinguishable` (uniform strict PPT distinguishers reading
  polynomially bounded advice).
* **Interactive-proof model:** `PromiseCZK` uses a strict oracle-PPT verifier (`IsOraclePPTOn`,
  whose strict clock bounds the verifier's own computation) with completeness `2 / 3` and
  soundness error `1 / 3` against unbounded provers as for `Cslib.Complexity.IP`. By contrast,
  [Vadhan2006, Definition 2.16] separately requires a polynomial transcript bound enforced by both
  honest parties against arbitrary counterparts; equivalence to that transcript-based model is not
  formalized here.

The zero-knowledge predicates of `CslibFrontier.Crypto.Computational.ZeroKnowledge` concern an
efficient prover that reads a witness of a polynomial-time relation at a security parameter given
separately from the instance. The condition here is the one the complexity class needs instead:
an unbounded prover without a witness, on the yes-instances of a promise problem, measured in the
instance length.

Bounded-error problems have such proofs (`PromiseBPP_subset_PromiseCZK`, `BPP_subset_CZK`):
the verifier decides alone, the prover replies with the empty word, and a simulator runs any
deviating verifier against that constant prover (`ComputationalZeroKnowledge.hasSimulation_const`).

## Main definitions

* `Cslib.Complexity.ComputationalZeroKnowledge.selectLaw`: length-indexed ensemble selection.
* `Cslib.Complexity.ComputationalZeroKnowledge.HasSimulation`: the simulation requirement.
* `Cslib.Complexity.PromiseCZK` and `Cslib.Complexity.CZK`: promise and language classes.

## Main results

* `Cslib.Complexity.ComputationalZeroKnowledge.hasSimulation_const`: a prover answering every
  message with one fixed word is simulated exactly.
* `Cslib.Complexity.PromiseBPP_subset_PromiseCZK`, `Cslib.Complexity.BPP_subset_CZK`.
* `Cslib.Complexity.CZK_subset_IP`: forgetting simulation gives an interactive proof.

## References

* [S. P. Vadhan, *An Unconditional Study of Computational Zero Knowledge*][Vadhan2006]
-/

public section

namespace Cslib.Complexity

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

namespace ComputationalZeroKnowledge

/-- The ensemble of output laws, indexed by the instance length, of the instance and auxiliary
word that `select` chooses at each length. A length without a choice carries the point mass on
the empty word, so two ensembles built from the same `select` agree there. -/
@[expose] noncomputable def selectLaw {α : Type} (select : ℕ → Option (α × List Bool))
    (law : α × List Bool → PMF (List Bool)) (n : ℕ) : PMF (List Bool) :=
  (select n).elim (PMF.pure []) law

/-- The prover family `P` is **auxiliary-input computational zero knowledge** on the instances
`yes`: for every strict oracle PPT verifier `V` reading the instance and an auxiliary word,
encoded as the pair `encProd enc encBits`, a single strict PPT simulator `S` on the same input
samples an output that is nonuniformly indistinguishable from the output of `V` after interacting
with `P` (`Cslib.Crypto.zkRealView`), over every polynomial bound `p` on the auxiliary word length
(`z.length ≤ p.eval n`) and every selection of instances in `yes`. The simulator is chosen after
`V` and before the polynomial bound `p`, the instances, the auxiliary words, and the distinguisher.

This is the library's stronger simulation requirement in strict oracle-PPT with polynomial advice,
compared against [Vadhan2006, Definition 2.18 and footnote 9, p. 1173] and the nonuniform
indistinguishability comparison of [Vadhan2006, Definition 2.12, p. 1171]: whereas
[Vadhan2006, Definition 2.18 and footnote 9, p. 1173] selects the simulator after both the
verifier and the polynomial `p` and uses auxiliary words of exact length `p(n)`, `HasSimulation`
requires a single strict PPT simulator `S` per verifier `V` across all polynomials `p` and covers
all auxiliary words with `z.length ≤ p.eval n`. The source bounds the gap of each nonuniform
distinguisher, which also reads the instance and the auxiliary word, by one negligible function of
the instance length over all yes-instances. Here each `select` chooses at most one instance and
auxiliary word per length, and the test reads polynomially bounded advice, which can hold that
choice; ranging over all `select` gives the source's uniform bound. -/
@[expose] def HasSimulation {α : Type} (enc : α ↪ List Bool) (yes : Set α)
    (P : α → Prover Unit) : Prop :=
  ∀ V : α × List Bool → FunctionOracleComp Unit (List Bool),
    IsOraclePPTOn (encProd enc encBits) encBits V →
    ∃ S : α × List Bool → ProbComp (List Bool),
      IsPPTOn (encProd enc encBits) encBits S ∧
      ∀ (p : Polynomial ℕ) (select : ℕ → Option (α × List Bool)),
        (∀ n a z, select n = some (a, z) → a ∈ yes ∧ (enc a).length = n ∧ z.length ≤ p.eval n) →
        Crypto.NonuniformlyIndistinguishable
          (selectLaw select fun x => Crypto.zkRealView (P x.1) (V x))
          (selectLaw select fun x => ProbComp.eval (S x))

/-- A prover that answers every message with one fixed word is zero knowledge on every set of
instances. The simulator runs the verifier itself and answers each of its messages with that
word, so its output has exactly the law of the verifier's output. -/
theorem hasSimulation_const {α : Type} (enc : α ↪ List Bool) (yes : Set α) (reply : List Bool) :
    HasSimulation enc yes fun _ => Prover.const reply := by
  intro V hV
  refine ⟨fun x => Prod.fst <$> ((V x).runState fun _ => pure reply).run (), ?_,
    fun _ select _ => ?_⟩
  · refine (hV.isPPTOn_runState (operationEncoding := encFinEnum Unit)
      (stateEncoding := encFinEnum Unit) (oracle := fun _ _ => pure reply)
      (prepare := id) (initial := fun _ => ()) (resources := fun _ _ => reply.length) .id'
      (ComputableInPolyTime.const (reply, ())).isPPTOn
      (.const ()) (fun _ _ => True) (fun _ => trivial) (.const reply.length)
      fun _ _ _ _ result hresult => ?_).map (.fst _ _)
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hresult
    exact ⟨trivial, le_rfl, Nat.le_add_right _ _⟩
  · have hlaw : (fun x : α × List Bool => Crypto.zkRealView (Prover.const reply) (V x)) =
        fun x => ProbComp.eval (Prod.fst <$> ((V x).runState fun _ => pure reply).run ()) := by
      funext x
      rw [ProbComp.eval_map, ProbOracleComp.eval_runState]
      rfl
    rw [hlaw]
    exact .refl _

end ComputationalZeroKnowledge

/-- **Computational zero knowledge for promise problems**: the promise problems with an
interactive proof, of completeness `2 / 3` and soundness error `1 / 3` against arbitrary provers,
whose honest prover is auxiliary-input computational zero knowledge on the yes-instances
(`ComputationalZeroKnowledge.HasSimulation`), with respect to the encoding `enc` of instances.
One honest prover per instance both convinces the verifier and is simulated. -/
@[expose] def PromiseCZK {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ (V : α → FunctionOracleComp Unit Bool) (P : α → Prover Unit),
    IsOraclePPTOn enc encBool V ∧
    (∀ a ∈ X.yes, 2 / 3 ≤ acceptProb (V a) (P a)) ∧
    (∀ a ∈ X.no, ∀ P', acceptProb (V a) P' ≤ 1 / 3) ∧
    ComputationalZeroKnowledge.HasSimulation enc X.yes P}

/-- **Computational zero knowledge for languages**: the decision problems whose promise problem
is in `PromiseCZK`. -/
@[expose] def CZK {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseCZK enc}

/-- **`PromiseBPP ⊆ PromiseCZK`**: a bounded-error algorithm is a verifier that sends no message,
so the prover answering with the empty word is honest, and it is zero knowledge because a
simulator can run any verifier against it (`ComputationalZeroKnowledge.hasSimulation_const`). -/
theorem PromiseBPP_subset_PromiseCZK {α : Type} (enc : α ↪ List Bool) :
    PromiseBPP enc ⊆ PromiseCZK enc := by
  intro X hX
  obtain ⟨M, hM, hyes, hno⟩ := mem_PromiseBPP_iff_exists_isPPTOn.mp hX
  have haccept (a : α) (P : Prover Unit) :
      acceptProb (ProbOracleComp.sample (M a)) P = ProbComp.eval (M a) true := by
    rw [acceptProb, Prover.run_sample, PMF.map_comp]
    exact congrFun (congrArg _ (PMF.map_id _)) true
  refine ⟨fun a => ProbOracleComp.sample (M a), fun _ => Prover.const [], hM.isOraclePPTOn,
    fun a ha => ?_, fun a ha P => ?_, ComputationalZeroKnowledge.hasSimulation_const enc X.yes []⟩
  · rw [haccept]
    ennreal_to_real using hyes a ha
  · rw [haccept]
    ennreal_to_real
    linarith [ProbComp.probability_not (M a) ▸ hno a ha]

/-- **`BPP ⊆ CZK`**: a bounded-error decider is a computational zero-knowledge proof in which the
prover says nothing. -/
theorem BPP_subset_CZK {α : Type} (enc : α ↪ List Bool) : BPP enc ⊆ CZK enc :=
  fun _ hA => PromiseBPP_subset_PromiseCZK enc hA

/-- A computational zero-knowledge proof is an interactive proof. -/
theorem CZK_subset_IP {α : Type} (enc : α ↪ List Bool) : CZK enc ⊆ IP enc := by
  rintro A ⟨V, P, hV, hc, hs, _⟩
  exact ⟨V, hV, ⟨fun a ha => ⟨P a, hc a ha⟩, hs⟩⟩

end Cslib.Complexity
