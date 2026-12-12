/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Power
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Walk
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.PolyTime

/-!
# Executable constraints and polynomial-time evaluation for killed-walk powering

The evaluator checks the original constraint at each used step against the two endpoint opinions.
It carries the runtime graph through rotation and relation calls, and obtains the reverse labels
from the same killed-power program used for the destination vertex. Agreement on valid encoded
vertices suffices to identify the result with the existing mathematical powered constraint.

The walk length, killing rate and finite edge-label type are fixed. The graph, starting vertex,
and both endpoint opinion tables are runtime data; their encodings are charged in full. This is
not a certificate uniform in varying walk lengths, killing rates or alphabet encodings.

## Main definitions

* `Cslib.PCP.RegularConstraintGraph.PowerInput`: runtime graph input, killed walk, and opinions.
* `Cslib.PCP.RegularConstraintGraph.powerRelationWithInput`: the Boolean powered constraint.
* `Cslib.PCP.RegularConstraintGraph.powerInputEncoding`: complete runtime input encoding.

## Main results

* `Cslib.PCP.RegularConstraintGraph.powerRelationWithInput_eq_true`: exact interpretation.
* `Cslib.PCP.RegularConstraintGraph.isPolyTime_powerRelationWithInput`: joint evaluation cost.

## References

* [I. Dinur, *The PCP theorem by gap amplification*][Dinur2007]
* [J. Radhakrishnan, *Gap amplification in PCPs using lazy random walks*][Radhakrishnan2006]
-/

public section

namespace Cslib.PCP.RegularConstraintGraph

open Turing.MultiTapeTM ComputableInPolyTime RotationMap

section

variable {P V W D α : Type*}

/-- Runtime graph input, a killed walk, and its two endpoint opinions. -/
abbrev PowerInput (P W D α : Type*) (T q : ℕ) :=
  P × (KilledDart W D T q ×
    ((WalkLabels D T → α) × (WalkLabels D T → α)))

/-- Check every used step. Unused steps accept, and each endpoint opinion is read at the exact
forward or reverse prefix specified by the mathematical powered constraint. -/
def powerRelationWithInput (rotate : P × (W × D) → W × D)
    (rel : P × ((W × D) × (α × α)) → Bool) (T q : ℕ) [NeZero q] :
    PowerInput P W D α T q → Bool
  | (input, dart, a, b) =>
    let returned := killedPowRotWithInput rotate T q (input, dart)
    (List.finRange T).all fun i =>
      if i.val < killTime dart.signals then
        rel (input, (walkAtWithInput rotate (input, dart.vertex, dart.labels) i.val, dart.labels i),
          a (.take i.val i.isLt.le dart.labels),
          b (.take (killTime dart.signals - (i.val + 1))
            ((Nat.sub_le _ _).trans (killTime_le _)) returned.labels))
      else true

/-- Valid encoded trajectories and original constraints give exactly the mathematical powered
constraint, including the reverse opinion queried at each step. -/
theorem powerRelationWithInput_eq_true
    (rotate : P × (W × D) → W × D) (rel : P × ((W × D) × (α × α)) → Bool)
    (input : P) (R : RegularConstraintGraph V D α) (encode : V → W)
    (hrotate : ∀ v d, rotate (input, encode v, d) =
      (encode (R.graph.rot (v, d)).1, (R.graph.rot (v, d)).2))
    (hrel : ∀ v d a b, rel (input, (encode v, d), a, b) = true ↔ R.rel (v, d) a b)
    (T q : ℕ) [NeZero q] (v : V) (k : Fin T → D) (c : Fin T → Fin q)
    (a b : WalkLabels D T → α) :
    powerRelationWithInput rotate rel T q (input, (encode v, k, c), a, b) = true ↔
      (R.power T q).rel (v, k, c) a b := by
  simp only [powerRelationWithInput, killedPowRotWithInput_eq rotate input R.graph encode hrotate,
    List.all_eq_true, List.mem_finRange, forall_const,
    walkAtWithInput_eq rotate input R.graph encode hrotate]
  constructor
  · intro h i hi
    have hstep := h ⟨i, hi.trans_le (killTime_le c)⟩
    simp only [ite_eq_left hi, hrel] at hstep
    exact hstep
  · intro h i
    split_ifs with hi
    · exact (hrel _ _ _ _).mpr (h i.val hi)
    · rfl

end

variable {P W D α : Type}
  {input : P ↪ List Bool} {vertex : W ↪ List Bool}
  {label : D ↪ List Bool} {alphabet : α ↪ List Bool}
  {rotate : P × (W × D) → W × D} {rel : P × ((W × D) × (α × α)) → Bool}

variable [Fintype D]

/-- The runtime graph, vertex, complete walk and both opinion tables are all stored explicitly. -/
@[expose] noncomputable def powerInputEncoding (input : P ↪ List Bool) (vertex : W ↪ List Bool)
    (label : D ↪ List Bool) (alphabet : α ↪ List Bool) (T q : ℕ)
    (signal : Fin q ↪ List Bool) : PowerInput P W D α T q ↪ List Bool :=
  encProd input (encProd (encProd vertex (encProd (encPi label) (encPi signal)))
    (encProd (encPi alphabet) (encPi alphabet)))

/-- Every original relation call, intermediate walk vertex, reverse-label table and opinion
lookup is charged. The finite dispatch depends only on the fixed walk parameters. -/
@[fun_prop]
theorem isPolyTime_powerRelationWithInput
    (hrotate : ComputableInPolyTime rotate
      (encProd input (encProd vertex label)) (encProd vertex label))
    (hrel : ComputableInPolyTime rel
      (encProd input (encProd (encProd vertex label) (encProd alphabet alphabet))) encBool)
    (T q : ℕ) [NeZero q] (signal : Fin q ↪ List Bool) :
    ComputableInPolyTime (powerRelationWithInput rotate rel T q)
      (powerInputEncoding input vertex label alphabet T q signal) encBool := by
  let enc := powerInputEncoding input vertex label alphabet T q signal
  have hbranch (s : (Fin T → D) × (Fin T → Fin q)) : ComputableInPolyTime
      (fun p : PowerInput P W D α T q =>
        powerRelationWithInput rotate rel T q (p.1, (p.2.1.1, s), p.2.2)) enc encBool := by
    have hreturned : ComputableInPolyTime
        (fun p : PowerInput P W D α T q => killedPowRotWithInput rotate T q (p.1, p.2.1.1, s))
        enc (encProd vertex (encProd (encPi label) (encPi signal))) := by
      have := rotationMap_killedPowRotWithInput hrotate T q signal
      polytime [enc, powerInputEncoding]
    let check (p : PowerInput P W D α T q) (i : Fin T) : Bool :=
      if i.val < killTime s.2 then
        rel (p.1, (walkAtWithInput rotate (p.1, p.2.1.1, s.1) i.val, s.1 i),
          p.2.2.1 (.take i.val i.isLt.le s.1),
          p.2.2.2 (.take (killTime s.2 - (i.val + 1)) ((Nat.sub_le _ _).trans (killTime_le _))
            (killedPowRotWithInput rotate T q (p.1, p.2.1.1, s)).2.1))
      else true
    have hcheck (i : Fin T) : ComputableInPolyTime (fun p => check p i) enc encBool := by
      by_cases hi : i.val < killTime s.2
      · have := rotationMap_walkAtWithInput hrotate T i.val
        have hleft : ComputableInPolyTime
            (fun p : PowerInput P W D α T q => p.2.2.1 (.take i.val i.isLt.le s.1))
            enc alphabet := (pi_apply alphabet _).comp ((snd _ _).snd'.fst')
        have hprefix : ComputableInPolyTime
            (fun k : Fin T → D => WalkLabels.take (killTime s.2 - (i.val + 1))
              ((Nat.sub_le _ _).trans (killTime_le _)) k)
            (encPi label) (encFinite (WalkLabels D T)) := .of_finite _
        have hright := ((snd _ _).snd'.snd').pi_apply' (hprefix.comp hreturned.snd'.fst')
        simp only [check, ite_eq_left hi]
        polytime [enc, powerInputEncoding]
      · simpa only [check, ite_eq_right hi] using (const (encIn := enc) true)
    rw [show (fun p : PowerInput P W D α T q =>
        powerRelationWithInput rotate rel T q (p.1, (p.2.1.1, s), p.2.2)) =
        fun p => (List.finRange T).all (check p) from
      funext fun ⟨_, _, _, _⟩ => rfl]
    exact allWithInput (encA := encFinEnum (Fin T)) (const (List.finRange T))
      ((snd _ _).finite_cases fun i => (hcheck i).comp (fst _ _))
  exact ((snd _ _).fst'.snd').finite_cases hbranch

end Cslib.PCP.RegularConstraintGraph
