/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExplicitBlockNetwork.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# The graph of an explicit block-counting network in polynomial time

The ports of the vertices of the explicit block-counting networks, on numbers
(`Turing.MultiTapePTM.explicitPortsNum`), are computable in polynomial time from the number of
intervals and the number of bits of a letter in unary and the schedule number in binary. Every
step is arithmetic on numbers polynomial in the input, except the digits of the schedule number,
which are read in binary.

## Main results

* `Turing.MultiTapePTM.computableInPolyTime_digitCount`,
  `Turing.MultiTapePTM.computableInPolyTime_firstAfterNum`,
  `Turing.MultiTapePTM.computableInPolyTime_edgeTargetNum`: digit counts, next appearances and
  edge targets.
* `Turing.MultiTapePTM.computableInPolyTime_explicitSrcNum`,
  `Turing.MultiTapePTM.computableInPolyTime_explicitTgtNum`: the endpoints of the explicit
  edges.
* `Turing.MultiTapePTM.computableInPolyTime_explicitPortsNum`: the ports of a vertex, as a list of
  binary numbers.
-/

public section

namespace Turing.MultiTapePTM

open MultiTapeTM ComputableInPolyTime

variable {k : ℕ} {α : Type} {input : α ↪ List Bool}

/-- **Digit counts are polynomial-time.** -/
theorem computableInPolyTime_digitCount {σ c δ i : α → ℕ}
    (hσ : ComputableInPolyTime σ input encNat) (hc : ComputableInPolyTime c input encUnary)
    (hδ : ComputableInPolyTime δ input encUnary) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => digitCount k (σ a) (c a) (δ a) (i a)) input encUnary := by
  polytime [digitCount]

attribute [local fun_prop] computableInPolyTime_digitCount

/-- Windows on numbers are polynomial-time. -/
theorem computableInPolyTime_inWindowNum {σ c i δ i' : α → ℕ}
    (hσ : ComputableInPolyTime σ input encNat) (hc : ComputableInPolyTime c input encUnary)
    (hi : ComputableInPolyTime i input encUnary) (hδ : ComputableInPolyTime δ input encUnary)
    (hi' : ComputableInPolyTime i' input encUnary) :
    ComputableInPolyTime (fun a => inWindowNum k (σ a) (c a) (i a) (δ a) (i' a)) input
      encBool := by
  polytime [inWindowNum]

attribute [local fun_prop] computableInPolyTime_inWindowNum

/-- **Next appearances are polynomial-time**: a search over the intervals. -/
theorem computableInPolyTime_firstAfterNum {q σ c i δ : α → ℕ}
    (hq : ComputableInPolyTime q input encUnary) (hσ : ComputableInPolyTime σ input encNat)
    (hc : ComputableInPolyTime c input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hδ : ComputableInPolyTime δ input encUnary) :
    ComputableInPolyTime (fun a => firstAfterNum k (q a) (σ a) (c a) (i a) (δ a)) input
      (encSilentOption encUnary) := by
  polytime [firstAfterNum]

attribute [local fun_prop] computableInPolyTime_firstAfterNum

/-- **Edge targets are polynomial-time.** -/
theorem computableInPolyTime_edgeTargetNum {q σ n : α → ℕ}
    (hq : ComputableInPolyTime q input encUnary) (hσ : ComputableInPolyTime σ input encNat)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => edgeTargetNum k (q a) (σ a) (n a)) input encUnary := by
  polytime [edgeTargetNum]

attribute [local fun_prop] computableInPolyTime_edgeTargetNum

/-- **The sources of the explicit edges are polynomial-time.** -/
theorem computableInPolyTime_explicitSrcNum {q m σ j : α → ℕ}
    (hq : ComputableInPolyTime q input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hσ : ComputableInPolyTime σ input encNat) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => explicitSrcNum k (q a) (m a) (σ a) (j a)) input encUnary := by
  polytime [explicitSrcNum, blockSrcNum]

/-- **The targets of the explicit edges are polynomial-time.** -/
theorem computableInPolyTime_explicitTgtNum {q m j : α → ℕ}
    (hq : ComputableInPolyTime q input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => explicitTgtNum k (q a) (m a) (j a)) input encUnary := by
  polytime [explicitTgtNum]

attribute [local fun_prop] computableInPolyTime_explicitSrcNum computableInPolyTime_explicitTgtNum

/-- **The ports of a vertex are polynomial-time**, as a list of binary numbers. -/
theorem computableInPolyTime_explicitPortsNum {q m σ v : α → ℕ}
    (hq : ComputableInPolyTime q input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hσ : ComputableInPolyTime σ input encNat) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a => explicitPortsNum k (q a) (m a) (σ a) (v a)) input
      (encList encNat) :=
  (by polytime [explicitPortsNum] : ComputableInPolyTime
    (fun a => explicitPortsNum k (q a) (m a) (σ a) (v a)) input (encList encUnary)).reencodeList
    unary_to_binary

end Turing.MultiTapePTM
