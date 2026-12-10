/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner, Erik Demaine
-/

import CslibFrontier.Computability.Complexity.Classes.TFNP.CoNP
import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.FewValues
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.PotentialLine
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.PotentialLineCollapse
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.PotentialLineNormalization
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.SOPLCollapse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Tests for `TFNP` subclasses, collapses, normalization, completeness, and oracle separations

Concrete `decide` and boundary witnesses across:
- `PotentialLine`, `PotentialLineCollapse`, `PotentialLineNormalization`, `SOPLCollapse`
- `CoNP` (`AdaptiveSearchReduction` non-vacuity)
- `Completeness` (wide-cost `PLS` and `n = 0` empty vertices)
- `Oracle` / `PropositionQ.FewValues` (`k = 2` separation between `NPkV` and `NPSV`)
-/

namespace CslibFrontierTests.TFNPPotentialLine

namespace PotentialLine

open Cslib Cslib.BitString Cslib.Complexity

private def n2 : Unit → ℕ := fun _ => 2

private def S2 (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, false] then [false, true]
  else if p.2 = [true, false] then [true, true] else p.2

private def P2 (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, true] then [false, false]
  else if p.2 = [true, true] then [true, false] else p.2

private def V2 (p : Unit × List Bool) : ℕ :=
  if p.2 = [false, false] then 0 else if p.2 = [false, true] then 1
  else if p.2 = [true, false] then 2 else 3

private def W2 (p : Unit × List Bool) : ℕ :=
  if p.2 = [true, true] then 0 else V2 p

-- `PPADS` vs `PPAD`, `SOPL` vs `EOPL`, pruning non-increasing edge `10 → 11`, and violation
-- relations `(R1)`/`(R2)` plus broken `LineSourcePromise`.
example :
    sinkOfLineRel n2 P2 S2 () [true, true] ∧
    endOfLineRel n2 P2 S2 () [true, false] ∧ ¬sinkOfLineRel n2 P2 S2 () [true, false] ∧
    ¬endOfLineRel n2 P2 S2 () [false, false] ∧ ¬sinkOfLineRel n2 P2 S2 () [false, false] ∧
    sinkOfPotentialLineRel n2 P2 S2 V2 () [false, true] ∧
    sinkOfPotentialLineRel n2 P2 S2 V2 () [true, true] ∧
    endOfPotentialLineRel n2 P2 S2 V2 () [true, false] ∧
    ¬sinkOfPotentialLineRel n2 P2 S2 V2 () [true, false] ∧
    ¬endOfPotentialLineRel n2 P2 S2 V2 () [false, false] := by
  unfold sinkOfLineRel endOfLineRel sinkOfPotentialLineRel endOfPotentialLineRel
  decide

example :
    hasOut n2 P2 S2 () [true, false] = true ∧
    hasPotentialOut n2 P2 S2 W2 () [true, false] = false ∧
    ¬endOfPotentialLineRel n2 P2 S2 W2 () [true, false] ∧
    ¬endOfPotentialLineRel n2 P2 S2 W2 () [true, true] ∧
    endOfLineRel n2 P2 S2 () [true, true] ∧
    endOfPotentialLineRel n2 P2 S2 W2 () [false, true] ∧
    potentialSucc n2 P2 S2 W2 ((), [true, false]) = [true, false] ∧
    potentialSucc n2 P2 S2 W2 ((), [false, false]) = [false, true] := by
  unfold endOfLineRel endOfPotentialLineRel
  decide

example :
    endOfPotentialLineViolationRel n2 P2 S2 W2 () [true, false] ∧
    sinkOfPotentialLineViolationRel n2 P2 S2 W2 () [true, false] := by
  unfold endOfPotentialLineViolationRel sinkOfPotentialLineViolationRel LineSourcePromise
  decide

example :
    endOfPotentialLineViolationRel n2 P2 S2 V2 () [true, false] ∧
    ¬sinkOfPotentialLineViolationRel n2 P2 S2 V2 () [true, false] ∧
    ¬endOfPotentialLineViolationRel n2 P2 S2 V2 () [false, false] := by
  unfold endOfPotentialLineViolationRel sinkOfPotentialLineViolationRel LineSourcePromise
  decide

example :
    ¬LineSourcePromise n2 Prod.snd Prod.snd () ∧
    endOfPotentialLineViolationRel n2 Prod.snd Prod.snd V2 () [false, false] := by
  unfold endOfPotentialLineViolationRel LineSourcePromise
  decide

example :
    potentialLineBack n2 P2 S2 V2 ((), [true, false]) = [true, false] ∧
    potentialLineBack n2 P2 S2 W2 ((), [true, true]) = [true, false] ∧
    potentialLineBack n2 Prod.snd Prod.snd V2 ((), [true, true]) = [false, false] := by
  decide

end PotentialLine

namespace PotentialLineCollapse

open Cslib Cslib.BitString Cslib.Complexity

private def n1 : Unit → ℕ := fun _ => 1
private def S1 : Unit × List Bool → List Bool := fun _ => [true]
private def P1 : Unit × List Bool → List Bool := fun _ => [false]
private def V1 : Unit × List Bool → ℕ := fun p => binaryValue p.2
private def B2 : Unit → ℕ := fun _ => 2

private abbrev succ := soplPpadSucc n1 P1 S1 V1 n1 P1 S1
private abbrev pred := soplPpadPred n1 P1 S1 V1 n1 P1 S1
private abbrev pot := soplPpadPotential V1 n1 B2

-- 3-bit combined `EOPL` instance from `SOPL ∩ PPAD`: edges, potentials, exact ends, and decoding.
example :
    succ ((), [false, false, false]) = [true, true, false] ∧
    succ ((), [true, true, false]) = [true, true, true] ∧
    succ ((), [true, true, true]) = [true, true, true] ∧
    pred ((), [true, true, true]) = [true, true, false] ∧
    pred ((), [true, true, false]) = [false, false, false] ∧
    succ ((), [false, true, true]) = [false, true, false] ∧
    pred ((), [false, true, false]) = [false, true, true] ∧
    pot ((), [false, false, false]) < pot ((), [true, true, false]) ∧
    pot ((), [true, true, false]) < pot ((), [true, true, true]) ∧
    pot ((), [false, true, true]) < pot ((), [false, true, false]) ∧
    let E := endOfPotentialLineRel (fun a => n1 a + n1 a + 1) pred succ pot ()
    E [true, true, true] ∧ E [false, true, true] ∧ E [false, true, false] ∧
      ¬E [false, false, false] ∧ ¬E [true, true, false] ∧ ¬E [false, false, true] ∧
      ¬E [true, false, false] ∧ ¬E [true, false, true] ∧
    sinkOfPotentialLineRel n1 P1 S1 V1 () [true] ∧
    endOfLineRel n1 P1 S1 () [true] ∧ ¬sinkOfPotentialLineRel n1 P1 S1 V1 () [false] := by
  unfold endOfPotentialLineRel sinkOfPotentialLineRel endOfLineRel
  decide

end PotentialLineCollapse

namespace PotentialLineNormalization

open Cslib Cslib.BitString Cslib.Complexity

private def n2 : Unit → ℕ := fun _ => 2

private def S2 (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, false] then [false, true]
  else if p.2 = [true, false] then [true, true] else p.2

private def P2 (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, true] then [false, false]
  else if p.2 = [true, true] then [true, false] else p.2

private def V2Shift (p : Unit × List Bool) : ℕ :=
  if p.2 = [false, false] then 5 else if p.2 = [false, true] then 7
  else if p.2 = [true, false] then 10 else 12

-- Nonzero source potential `V(00) = 5` shifted into normalized 3-bit promised instance.
example :
    LineSourcePromise n2 P2 S2 () ∧ ¬PromisedPotentialLine n2 P2 S2 V2Shift () ∧
    normalizedPotential V2Shift ((), [false, false, false]) = 0 ∧
    normalizedPotential V2Shift ((), [true, false, false]) = 6 ∧
    normalizedPotential V2Shift ((), [true, true, true]) = 13 ∧
    endOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 P2 S2 V2Shift) (normalizedPotentialSucc n2 P2 S2 V2Shift)
      (normalizedPotential V2Shift) () [true, false, true] ∧
    sinkOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 P2 S2 V2Shift) (normalizedPotentialSucc n2 P2 S2 V2Shift)
      (normalizedPotential V2Shift) () [true, true, true] ∧
    endOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 P2 S2 V2Shift) (normalizedPotentialSucc n2 P2 S2 V2Shift)
      (normalizedPotential V2Shift) () [true, true, false] ∧
    ¬sinkOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 P2 S2 V2Shift) (normalizedPotentialSucc n2 P2 S2 V2Shift)
      (normalizedPotential V2Shift) () [true, true, false] ∧
    ¬endOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 P2 S2 V2Shift) (normalizedPotentialSucc n2 P2 S2 V2Shift)
      (normalizedPotential V2Shift) () [true, false, false] := by
  decide

-- Failed source-promise boundaries: fixpoint (`S = P = id`) has zero raw promised solutions;
-- broken predecessor (`P(00) = 01`); zero-width (`n = 0`).
private def P2BadZero (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, false] then [false, true] else P2 p

private def n0 : Unit → ℕ := fun _ => 0
private def V0 : Unit × List Bool → ℕ := fun _ => 9

example :
    ¬LineSourcePromise n2 Prod.snd Prod.snd () ∧
    (∀ b₁ b₂ : Bool, ¬endOfPotentialLinePromisedRel n2 Prod.snd Prod.snd V2Shift () [b₁, b₂]) ∧
    sinkOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 Prod.snd Prod.snd V2Shift)
      (normalizedPotentialSucc n2 Prod.snd Prod.snd V2Shift)
      (normalizedPotential V2Shift) () [true, false, false] ∧
    normalizedViolationBack n2 Prod.snd Prod.snd V2Shift ((), [true, false, false]) =
      [false, false] ∧
    sinkOfPotentialLineViolationRel n2 Prod.snd Prod.snd V2Shift () [false, false] ∧
    ¬LineSourcePromise n2 P2BadZero S2 () ∧
    hasPotentialOut n2 P2BadZero S2 V2Shift () [false, false] = true ∧
    ¬endOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 P2BadZero S2 V2Shift)
      (normalizedPotentialSucc n2 P2BadZero S2 V2Shift)
      (normalizedPotential V2Shift) () [true, false, false] ∧
    normalizedViolationBack n2 P2BadZero S2 V2Shift ((), [true, false, true]) = [false, false] ∧
    ¬LineSourcePromise n0 Prod.snd Prod.snd () ∧
    sinkOfPotentialLinePromisedRel (normalizedPotentialWidth n0)
      (normalizedPotentialPred n0 Prod.snd Prod.snd V0)
      (normalizedPotentialSucc n0 Prod.snd Prod.snd V0)
      (normalizedPotential V0) () [true] ∧
    ¬endOfPotentialLinePromisedRel (normalizedPotentialWidth n0)
      (normalizedPotentialPred n0 Prod.snd Prod.snd V0)
      (normalizedPotentialSucc n0 Prod.snd Prod.snd V0)
      (normalizedPotential V0) () [false] ∧
    normalizedViolationBack n0 Prod.snd Prod.snd V0 ((), [true]) = [] := by
  unfold sinkOfPotentialLineViolationRel
  decide

-- Equal-potential (`V(S u) = V u`) pruning boundaries (`VEqSink` and `VEqMid`).
private def SChain (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, false] then [false, true]
  else if p.2 = [false, true] then [true, true] else p.2

private def PChain (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, true] then [false, false]
  else if p.2 = [true, true] then [false, true] else p.2

private def VEqSink (p : Unit × List Bool) : ℕ :=
  if p.2 = [false, false] then 1 else if p.2 = [false, true] then 4
  else if p.2 = [true, true] then 4 else 0

private def SFull (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, false] then [false, true]
  else if p.2 = [false, true] then [true, false]
  else if p.2 = [true, false] then [true, true] else p.2

private def PFull (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, true] then [false, false]
  else if p.2 = [true, false] then [false, true]
  else if p.2 = [true, true] then [true, false] else p.2

private def VEqMid (p : Unit × List Bool) : ℕ :=
  if p.2 = [false, false] then 1 else if p.2 = [false, true] then 5
  else if p.2 = [true, false] then 5 else 8

example :
    sinkOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 PChain SChain VEqSink)
      (normalizedPotentialSucc n2 PChain SChain VEqSink)
      (normalizedPotential VEqSink) () [true, false, true] ∧
    ¬endOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 PChain SChain VEqSink)
      (normalizedPotentialSucc n2 PChain SChain VEqSink)
      (normalizedPotential VEqSink) () [true, true, true] ∧
    normalizedViolationBack n2 PChain SChain VEqSink ((), [true, false, true]) = [false, true] ∧
    endOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 PFull SFull VEqMid)
      (normalizedPotentialSucc n2 PFull SFull VEqMid)
      (normalizedPotential VEqMid) () [true, true, false] ∧
    ¬sinkOfPotentialLinePromisedRel (normalizedPotentialWidth n2)
      (normalizedPotentialPred n2 PFull SFull VEqMid)
      (normalizedPotentialSucc n2 PFull SFull VEqMid)
      (normalizedPotential VEqMid) () [true, true, false] ∧
    normalizedViolationBack n2 PFull SFull VEqMid ((), [true, true, false]) = [false, true] := by
  decide

end PotentialLineNormalization

namespace SOPLCollapse

open Cslib Cslib.BitString Cslib.Complexity

private def n1 : Unit → ℕ := fun _ => 1
private def N1 : Unit × List Bool → List Bool := fun _ => [false]
private def C1 : Unit × List Bool → ℕ := fun p => binaryValue p.2
private def S2 : Unit × List Bool → List Bool := fun _ => [true]
private def P2 : Unit × List Bool → List Bool := fun _ => [false]
private def B2 : Unit → ℕ := fun _ => 2

private abbrev succ := plsPpadsSucc n1 N1 C1 n1 P2 S2
private abbrev pred := plsPpadsPred n1 N1 C1 n1 P2 S2
private abbrev pot := plsPpadsPotential n1 C1 n1 B2

-- 5-bit combined `SOPL` instance from `PLS ∩ PPADS`: intra/inter-gadget paths and both sink types.
example :
    succ ((), [true, false, false, false, false]) = [true, false, false, false, true] ∧
    succ ((), [true, false, false, false, true]) = [true, false, false, true, false] ∧
    succ ((), [true, false, false, true, false]) = [false, true, false, false, false] ∧
    pred ((), [false, true, false, false, false]) = [true, false, false, true, false] ∧
    pot ((), [true, false, false, false, false]) = 4 ∧
    pot ((), [false, true, false, false, false]) = 8 ∧
    succ ((), [true, true, false, false, false]) = [true, false, true, false, true] ∧
    succ ((), [true, false, true, false, true]) = [true, false, true, false, true] ∧
    pred ((), [true, false, true, false, true]) = [true, true, false, false, false] ∧
    let S := sinkOfPotentialLineRel (plsPpadsWidth n1 n1) pred succ pot ()
    S [false, false, false, false, false] ∧
      S [false, true, false, false, false] ∧
      S [true, false, true, false, true] ∧
      ¬S [true, false, false, false, false] ∧
      ¬S [true, false, false, true, false] ∧
      ¬S [true, false, true, false, false] := by
  unfold sinkOfPotentialLineRel
  decide

end SOPLCollapse

namespace CoNPCompletenessAndOracle

open Cslib Cslib.BitString Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

-- Non-vacuous 2-step `AdaptiveSearchReduction` witness.
private def echoTotalRel (b : Bool) (w : List Bool) : Prop := w = [b]

private theorem echoTotalRel_mem_TFNP : echoTotalRel ∈ TFNP encBool := by
  refine ⟨mem_FNP.mpr ⟨⟨Polynomial.C 1, fun _ _ h => by simp [echoTotalRel] at h; simp [h]⟩,
    fun p => decide (p.2 = [p.1]), by fun_prop, fun _ _ => by simp [echoTotalRel]⟩,
    fun b => ⟨[b], rfl⟩⟩

private noncomputable def twoStepBoolReduction :
    AdaptiveSearchReduction encBool encBool ({true} : Set Bool) echoTotalRel where
  steps := Polynomial.C 2
  stateBound := Polynomial.C 2
  init := fun _ => []
  query := fun p => p.1
  update := fun p => p.1.2.take 1 ++ p.2.take 1
  finish := fun p => p.2.headD false
  init_polyTime := const []
  query_polyTime := fst encBool encBits
  update_polyTime := by fun_prop
  finish_polyTime := by fun_prop
  init_length_le := fun _ => by simp
  update_length_le := fun _ _ _ _ _ => by simp; omega
  correct := fun a ws hlen htr => by
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hlen
    have h0 : w0 = [a] := by simpa [echoTotalRel] using htr 0 (by simp)
    have h1 : w1 = [a] := by simpa [echoTotalRel] using htr 1 (by simp)
    subst h0 h1
    cases a <;> simp [replayState]

example : ({true} : Set Bool) ∈ NP encBool ∧ ({true} : Set Bool) ∈ coNP encBool :=
  twoStepBoolReduction.mem_NP_inter_coNP echoTotalRel_mem_TFNP

-- Completeness boundaries: 5-bit cost (`17`) on 1-bit vertex, and `n = 0` empty vertices.
private def neighbor1 (_ : Bool × List Bool) : List Bool := [false]
private def costWide (p : Bool × List Bool) : ℕ := if p.2.headD false then 17 else 3

example :
    localOptRel (fun _ : Bool => 1) neighbor1 costWide false [false] ∧
    ¬localOptRel (fun _ : Bool => 1) neighbor1 costWide false [true] ∧
    binaryWord 5 17 = [true, false, false, false, true] ∧
    binaryValue [true, false, false, false, true] = 17 ∧
    pigeonRel (fun _ : Bool => 0) (fun p => p.2) false [] ∧
    endOfLineRel (fun _ : Bool => 0) (fun p => p.2) (fun p => p.2) false [] ∧
    leafRel (fun _ : Bool => 0) (fun p => p.2) (fun p => p.2) false [] := by
  unfold localOptRel pigeonRel endOfLineRel leafRel hasIn hasOut hasOddDegree undirectedEdge
    zeroVertex neighbor1 costWide
  decide

-- Oracle `k = 2` boundary separating `NPkV 2` from `NPSV` and `NPkV 1`.
private def bothBits (_ w : List Bool) : Prop := w = [false] ∨ w = [true]

private theorem bothBits_mem_FNPWithOracle (A : Set (List Bool)) :
    bothBits ∈ FNPWithOracle A encBits := by
  refine ⟨⟨1, fun _ w h => by rcases h with rfl | rfl <;> simp⟩,
    fun xw => decide (xw.2 = [false]) || decide (xw.2 = [true]), ?_,
    fun _ _ => by simp [bothBits]⟩
  exact (show ComputableInPolyTime (fun xw : List Bool × List Bool =>
    decide (xw.2 = [false]) || decide (xw.2 = [true])) (encProd encBits encBits) encBool by
      fun_prop).computableInPolyTimeWithOracle A

example (A : Set (List Bool)) : bothBits ∈ NPkVWithOracle A encBits 2 ∧
    bothBits ∉ NPSVWithOracle A encBits ∧ bothBits ∉ NPkVWithOracle A encBits 1 := by
  refine ⟨⟨FNPWithOracle_subset_NPMVWithOracle (bothBits_mem_FNPWithOracle A),
    fun _ => ⟨{[false], [true]}, Finset.card_le_two, fun w h => by
      rcases h with rfl | rfl <;> simp⟩⟩, fun h => ?_, fun h => ?_⟩
  · simpa using h.2 [] [false] [true] (.inl rfl) (.inr rfl)
  · obtain ⟨s, hs, hRs⟩ := h.2 []
    simpa using Finset.card_le_one.1 hs _ (hRs [false] (.inl rfl)) _ (hRs [true] (.inr rfl))

end CoNPCompletenessAndOracle

end CslibFrontierTests.TFNPPotentialLine
