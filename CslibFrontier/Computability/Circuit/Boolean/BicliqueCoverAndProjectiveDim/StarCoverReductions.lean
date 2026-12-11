/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.Invariants
public import CslibFrontier.Computability.Circuit.Depth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast

/-!
# Depth-3 Unbounded DAG Conversion to Two-Level Star Covers

This module provides the combinatorial core behind the two-level star-cover lower-bound reductions
in `CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim`:

* Translating depth-1 `AltFormula` clauses into `CoBicliqueClause`s and bounding `AltFormula.size`,
* Converting any depth-`≤ 3` unbounded-fan-in DAG computing a selector-switched bipartite matrix
  into a two-level co-biclique star cover of cost at most `(C.size + 2) ^ 2`, and
* Selector-bit input packing (`selfDualInp`) and the real-exponent arithmetic envelope connecting
  `2 ^ (c * m) < (s + 2) ^ 2` to `2 ^ ((c / 8) * n) < s`.

## Main definitions

* `Cslib.Circuits.Boolean.altClauseToCoBiclique`: co-biclique clause associated to a depth-1
  disjunctive `AltFormula`.
* `Cslib.Circuits.Boolean.IsSplitInput`: coordinate-separation contract for bipartite input maps.
* `Cslib.Circuits.Boolean.selfDualInp`: selector-bit input packing `(sel, u, v, 0…)` into
  `BitString n`.

## Main results

* `Cslib.Circuits.Boolean.eval_altClauseToCoBiclique_iff`,
  `Cslib.Circuits.Boolean.one_add_length_le_altFormula_size`: semantics and size bound for
  depth-3 `AltFormula` star covers.
* `Cslib.Circuits.Boolean.starCoverCost_le_sq_of_depthThree_selfDual`: any depth-`≤ 3` unbounded
  circuit computing `sel != A u v` satisfies `bipartiteStarCoverCost A ≤ (C.size + 2) ^ 2`
  [Jukna2006], [PaturiSaksZane2000].
* `Cslib.Circuits.Boolean.selfDualInp_slice_eq`,
  `Cslib.Circuits.Boolean.starCoverCost_exp_to_circuitSize_gt`: slice evaluation and exponential
  size transfer for the self-dualized language.

## Implementation notes

* `stripNot` chases zero-cost `.not` chains to polarized literals or `.and`/`.or` gates. Polarized
  gate invariants are packaged into `Prop`-valued structures (`StripNotGateProps`,
  `PolarizedGateProp`, `IsExpandableEffOr`, `IsDepthBoundedNode`, `IsDepthOneEffOrLeaf`) and
  coordinate separation into `IsSplitInput`, avoiding positional conjunction projections.
* `expandEffOrAux` and `expandEffAndAux` perform fuel-indexed top-down expansion by topological
  rank `strippedRank`, collapsing all depth-`≤ 1` effective-`OR` leaves into one co-biclique term
  and converting each depth-`≤ 2` effective-`AND` gate into a conjunction of at most `C.size + 2`
  co-bicliques.
* All internal `.not`-chasing and expansion definitions stay `private`, exposing only
  `starCoverCost_le_sq_of_depthThree_selfDual` and the self-dual input helpers.

## References

* [S. Jukna, *On graph complexity*][Jukna2006]
* [R. Paturi, M. E. Saks, F. Zane, *Exponential lower bounds for depth 3 Boolean
  circuits*][PaturiSaksZane2000]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Cslib.Circuits

/-! ### Section 1: Depth-1 `AltFormula` co-biclique clauses and size bound -/

section AltFormulaStarCover

/-- Co-biclique clause `(rowSet × V) ∪ (U × colSet)` induced by a depth-1 disjunctive `AltFormula`
over `m₁ + m₂` variables. -/
def altClauseToCoBiclique {m₁ m₂ : ℕ} (c : AltFormula (m₁ + m₂) 1) :
    Cslib.CoBicliqueClause (BitString m₁) (BitString m₂) where
  rowSet := {u | ∃ lit ∈ c, ∃ i₁ : Fin m₁, lit.1 = Fin.castAdd m₂ i₁ ∧ u i₁ = lit.2}
  colSet := {v | ∃ lit ∈ c, ∃ i₂ : Fin m₂, lit.1 = Fin.natAdd m₁ i₂ ∧ v i₂ = lit.2}

/-- A depth-1 `OR` clause evaluates to `true` on `Fin.append u v` iff `(u, v)` is covered by
`altClauseToCoBiclique c`. -/
theorem eval_altClauseToCoBiclique_iff {m₁ m₂ : ℕ} (c : AltFormula (m₁ + m₂) 1)
    (u : BitString m₁) (v : BitString m₂) :
    AltFormula.eval .or c (Fin.append u v) = true ↔
      u ∈ (altClauseToCoBiclique c).rowSet ∨ v ∈ (altClauseToCoBiclique c).colSet := by
  simp only [AltFormula.eval, List.any_eq_true, Logic.PL.Literal.eval, beq_iff_eq,
    altClauseToCoBiclique, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, pol⟩, hlit, hev⟩
    induction k using Fin.addCases with
    | left i₁ =>
      rw [Fin.append_left] at hev
      exact Or.inl ⟨(Fin.castAdd m₂ i₁, pol), hlit, i₁, rfl, hev⟩
    | right i₂ =>
      rw [Fin.append_right] at hev
      exact Or.inr ⟨(Fin.natAdd m₁ i₂, pol), hlit, i₂, rfl, hev⟩
  · rintro (⟨lit, hlit, i₁, hi₁, hu⟩ | ⟨lit, hlit, i₂, hi₂, hv⟩)
    · refine ⟨lit, hlit, ?_⟩
      rw [hi₁, Fin.append_left]
      exact hu
    · refine ⟨lit, hlit, ?_⟩
      rw [hi₂, Fin.append_right]
      exact hv

/-- Every depth-2 alternating formula `g : AltFormula n 2` satisfies
`1 + g.length ≤ AltFormula.size g`. -/
theorem one_add_length_le_altFormula_size {n : ℕ} (g : AltFormula n 2) :
    1 + g.length ≤ AltFormula.size g := by
  have hsum : g.length ≤ (g.map AltFormula.size).sum := by
    induction g with
    | nil => simp
    | cons c cs ih =>
      have hc1 : 1 ≤ AltFormula.size c := by
        simp only [AltFormula.size]
        omega
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  change 1 + g.length ≤ 1 + (g.map AltFormula.size).sum
  omega

end AltFormulaStarCover

/-! ### Section 2: Depth-3 unbounded DAG conversion to two-level star covers -/

section DepthThreeDAGToStarCover

/-- Coordinates of a bipartite input map `inp u v : BitString n` partition into left coordinates
(depending only on `u`) and right coordinates (depending only on `v`). -/
structure IsSplitInput {n m : ℕ} (inp : BitString m → BitString m → BitString n)
    (isLeftCoord : Fin n → Bool) : Prop where
  /-- Left coordinates depend only on `u`. -/
  left_indep : ∀ i u v₁ v₂, isLeftCoord i = true → inp u v₁ i = inp u v₂ i
  /-- Right coordinates depend only on `v`. -/
  right_indep : ∀ i u₁ u₂ v, isLeftCoord i = false → inp u₁ v i = inp u₂ v i

private def wireRankUnb {n g : ℕ} : Wire n g → ℕ
  | .input _ => 0
  | .gate j => j.val + 1

/-- Chase zero-cost `.not` chains in `p : Program Unbounded.signature n g` down to a literal
`Sum.inl (i, pol)` or an `.and`/`.or` gate `Sum.inr (j, pol)`. -/
private def stripNot {n g : ℕ} (p : Program Unbounded.signature n g)
    (w : Wire n g) (pol : Bool) : (Fin n × Bool) ⊕ (Fin g × Bool) :=
  match w with
  | .input i => Sum.inl (i, pol)
  | .gate j =>
    match h : (p.lines j).op with
    | .not =>
      stripNot p ((p.lines j).wires ⟨0, by simp [h]⟩) (!pol)
    | .and _ => Sum.inr (j, pol)
    | .or _ => Sum.inr (j, pol)
termination_by wireRankUnb w
decreasing_by
  cases hw : (p.lines j).wires ⟨0, by simp [h]⟩ with
  | input _ => exact Nat.succ_pos _
  | gate j' => exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate j _ j' hw)

/-- Evaluate a stripped node (literal or polarized non-`.not` gate) on input `x`. -/
private def evalStripped {n g : ℕ} (p : Program Unbounded.signature n g) (x : BitString n) :
    (Fin n × Bool) ⊕ (Fin g × Bool) → Bool
  | Sum.inl (i, b) => x i == b
  | Sum.inr (j, b) => p.eval Unbounded.interpretation x j == b

/-- Whether polarized non-`.not` gate `(j, b)` acts as an effective disjunction. -/
private def isEffOrOp : Unbounded.Op → Bool → Bool
  | .not, _ => false
  | .and _, b => !b
  | .or _, b => b

private def childPolOp : Unbounded.Op → Bool → Bool
  | .not, b => !b
  | .and _, b => b
  | .or _, b => b

/-- Unique polarity making a non-`.not` gate act as an effective `OR` (negated for `AND`). -/
private def effOrPol : Unbounded.Op → Bool
  | .not => true
  | .and _ => false
  | .or _ => true

private theorem eq_effOrPol_of_isEffOr {op : Unbounded.Op} {b : Bool} (hne : op ≠ .not)
    (h : isEffOrOp op b = true) : b = effOrPol op := by
  cases op <;> cases b <;> simp_all [isEffOrOp, effOrPol]

private theorem eq_not_effOrPol_of_isEffAnd {op : Unbounded.Op} {b : Bool} (hne : op ≠ .not)
    (h : isEffOrOp op b = false) : b = !effOrPol op := by
  cases op <;> cases b <;> simp_all [isEffOrOp, effOrPol]

section ProgramProps

variable {n g : ℕ} (p : Program Unbounded.signature n g)

/-- Structural properties of a gate reached by chasing `.not` chains from wire `w`. -/
private structure StripNotGateProps (w : Wire n g) (j : Fin g) : Prop where
  op_ne_not : (p.lines j).op ≠ .not
  depth_le : p.depthsWith Unbounded.andOrCost j ≤ p.wireDepthsWith Unbounded.andOrCost w
  val_lt_rank : j.val < wireRankUnb w

/-- A polarized non-`.not` gate `(j, b)` of effective polarity `effOr` and `andOrCost`-depth
`≤ D`. -/
private structure PolarizedGateProp (j : Fin g) (b effOr : Bool) (D : ℕ) : Prop where
  op_ne_not : (p.lines j).op ≠ .not
  isEffOr : isEffOrOp (p.lines j).op b = effOr
  depth_le : p.depthsWith Unbounded.andOrCost j ≤ D

/-- Condition under which `expandEffOrAux` expands a polarized gate `(j, b)`: it is an effective
`OR` gate of `andOrCost`-depth at least `2`. -/
private structure IsExpandableEffOr (j : Fin g) (b : Bool) : Prop where
  op_ne_not : (p.lines j).op ≠ .not
  isEffOr : isEffOrOp (p.lines j).op b = true
  two_le_depth : 2 ≤ p.depthsWith Unbounded.andOrCost j

/-- Depth-bounded invariant for top-down gate expansion: every gate node has depth `≤ D`, and at
`D = topDepth` it has effective polarity `topEffOr`. -/
private structure IsDepthBoundedNode (nd : (Fin n × Bool) ⊕ (Fin g × Bool))
    (D topDepth : ℕ) (topEffOr : Bool) : Prop where
  of_inr : ∀ j b, nd = Sum.inr (j, b) →
    (p.lines j).op ≠ .not ∧
    p.depthsWith Unbounded.andOrCost j ≤ D ∧
    (D = topDepth → isEffOrOp (p.lines j).op b = topEffOr)

/-- A stripped node is a depth-`≤ 1` effective-`OR` leaf (either an input literal or a depth-`≤ 1`
effective-`OR` gate). -/
private structure IsDepthOneEffOrLeaf (item : (Fin n × Bool) ⊕ (Fin g × Bool)) : Prop where
  of_inr : ∀ j b, item = Sum.inr (j, b) → PolarizedGateProp p j b true 1

private theorem eval_stripNot (x : BitString n) (w : Wire n g) (pol : Bool) :
    evalStripped p x (stripNot p w pol) = (p.trace Unbounded.interpretation x w == pol) := by
  refine p.wire_induction
    (P := fun w => ∀ b : Bool,
      evalStripped p x (stripNot p w b) = (p.trace Unbounded.interpretation x w == b))
    (fun i b => by simp [stripNot, evalStripped, Program.trace]) (fun j ih b => ?_) w pol
  unfold stripNot
  split
  · rename_i hnot
    rw [ih ⟨0, by simp [hnot]⟩ (!b), p.trace_gate,
      Unbounded.interpretation_of_op_eq_not hnot]
    cases p.trace Unbounded.interpretation x ((p.lines j).wires ⟨0, by simp [hnot]⟩) <;>
      cases b <;> rfl
  · rfl
  · rfl

private theorem stripNot_gate_props (w : Wire n g) (pol : Bool) {j : Fin g} {b : Bool}
    (h : stripNot p w pol = Sum.inr (j, b)) : StripNotGateProps p w j := by
  refine p.wire_induction
    (P := fun w => ∀ (pol : Bool) {j : Fin g} {b : Bool},
      stripNot p w pol = Sum.inr (j, b) → StripNotGateProps p w j)
    (fun i pol _ _ hc => by simp [stripNot] at hc)
    (fun k ih pol j' b' hc => ?_) w pol h
  unfold stripNot at hc
  split at hc
  · rename_i hnot
    have hch := ih ⟨0, by simp [hnot]⟩ (!pol) hc
    have hle := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k ⟨0, by simp [hnot]⟩
    have hcost0 : Unbounded.andOrCost (p.lines k).op = 0 := by
      rw [hnot]
      rfl
    rw [hcost0, add_zero] at hle
    have hwlt : wireRankUnb ((p.lines k).wires ⟨0, by simp [hnot]⟩) < k.val + 1 := by
      cases hw : (p.lines k).wires ⟨0, by simp [hnot]⟩ with
      | input _ => exact Nat.succ_pos _
      | gate k' => exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate k _ k' hw)
    exact ⟨hch.op_ne_not, hch.depth_le.trans hle, hch.val_lt_rank.trans hwlt⟩
  · rename_i m hand
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    exact ⟨by simp [hand], le_rfl, Nat.lt_succ_self _⟩
  · rename_i m hor
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    exact ⟨by simp [hor], le_rfl, Nat.lt_succ_self _⟩

private theorem eval_effOr (x : BitString n) (j : Fin g) (b : Bool)
    (hne : (p.lines j).op ≠ .not) (hor : isEffOrOp (p.lines j).op b = true) :
    (p.eval Unbounded.interpretation x j == b) = true ↔
      ∃ a : Fin (p.lines j).op.arity,
        evalStripped p x (stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b)) = true :=
  by
  simp only [eval_stripNot]
  rw [← p.lines_eval]
  rcases hl : p.lines j with ⟨op, wires⟩
  rw [hl] at hne hor
  cases op with
  | not => exact absurd rfl hne
  | and m =>
    cases b
    · simp [Line.eval, Unbounded.interpretation_and, childPolOp, Program.trace]
    · cases hor
  | or m =>
    cases b
    · cases hor
    · simp [Line.eval, Unbounded.interpretation_or, childPolOp, Program.trace]

private theorem eval_effAnd (x : BitString n) (j : Fin g) (b : Bool)
    (hne : (p.lines j).op ≠ .not) (hand : isEffOrOp (p.lines j).op b = false) :
    (p.eval Unbounded.interpretation x j == b) = true ↔
      ∀ a : Fin (p.lines j).op.arity,
        evalStripped p x (stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b)) = true :=
  by
  simp only [eval_stripNot]
  rw [← p.lines_eval]
  rcases hl : p.lines j with ⟨op, wires⟩
  rw [hl] at hne hand
  cases op with
  | not => exact absurd rfl hne
  | and m =>
    cases b
    · cases hand
    · simp [Line.eval, Unbounded.interpretation_and, childPolOp, Program.trace]
  | or m =>
    cases b
    · simp [Line.eval, Unbounded.interpretation_or, childPolOp, Program.trace]
    · cases hand

private def strippedRank : (Fin n × Bool) ⊕ (Fin g × Bool) → ℕ
  | Sum.inl _ => 0
  | Sum.inr (j, _) => j.val + 1

private theorem strippedRank_stripNot_le (j : Fin g) (a : Fin (p.lines j).op.arity) (pol : Bool) :
    strippedRank (stripNot p ((p.lines j).wires a) pol) ≤ j.val := by
  cases hsn : stripNot p ((p.lines j).wires a) pol with
  | inl _ => exact Nat.zero_le _
  | inr _ =>
    have hprops := stripNot_gate_props p _ _ hsn
    have hw : wireRankUnb ((p.lines j).wires a) < j.val + 1 := by
      cases hw0 : (p.lines j).wires a with
      | input _ => exact Nat.succ_pos _
      | gate k => exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate j a k hw0)
    have hrk := hprops.val_lt_rank
    dsimp only [strippedRank]
    omega

/-- A stripped child of a non-`.not` gate of depth `≤ D` has depth `≤ D - 1`. -/
private theorem child_stripNot_props {j : Fin g} {D : ℕ} (hne : (p.lines j).op ≠ .not)
    (hjD : p.depthsWith Unbounded.andOrCost j ≤ D) (a : Fin (p.lines j).op.arity) (pol : Bool)
    {k : Fin g} {c : Bool} (hkc : stripNot p ((p.lines j).wires a) pol = Sum.inr (k, c)) :
    (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k ≤ D - 1 := by
  have hprops := stripNot_gate_props p _ _ hkc
  have hcost : Unbounded.andOrCost (p.lines j).op = 1 := Unbounded.andOrCost_eq_one_of_ne_not hne
  have hadd := p.wireDepthsWith_lines_add_le Unbounded.andOrCost j a
  have hkd := hprops.depth_le
  exact ⟨hprops.op_ne_not, by omega⟩

private def isExpandableEffOrBool (j : Fin g) (b : Bool) : Bool :=
  decide ((p.lines j).op ≠ .not) && isEffOrOp (p.lines j).op b &&
    decide (2 ≤ p.depthsWith Unbounded.andOrCost j)

private theorem isExpandableEffOrBool_eq_true_iff (j : Fin g) (b : Bool) :
    isExpandableEffOrBool p j b = true ↔ IsExpandableEffOr p j b := by
  simp only [isExpandableEffOrBool, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Fuel-indexed recursive expansion of effective `OR` gates of `andOrCost`-depth `≥ 2`. -/
private def expandEffOrAux :
    ℕ → (Fin n × Bool) ⊕ (Fin g × Bool) → List ((Fin n × Bool) ⊕ (Fin g × Bool))
  | 0, nd => [nd]
  | _ + 1, Sum.inl lit => [Sum.inl lit]
  | fuel + 1, Sum.inr (j, b) =>
    if isExpandableEffOrBool p j b then
      (List.finRange (p.lines j).op.arity).flatMap fun a =>
        expandEffOrAux fuel (stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b))
    else
      [Sum.inr (j, b)]

private theorem evalStripped_iff_mem_expandEffOrAux (x : BitString n) :
    ∀ (fuel : ℕ) (nd : (Fin n × Bool) ⊕ (Fin g × Bool)),
      evalStripped p x nd = true ↔
        ∃ item ∈ expandEffOrAux p fuel nd, evalStripped p x item = true
  | 0, nd => by simp [expandEffOrAux]
  | _ + 1, Sum.inl lit => by
    simp only [expandEffOrAux, List.mem_singleton, exists_eq_left]
  | fuel + 1, Sum.inr (j, b) => by
    dsimp only [expandEffOrAux]
    cases hbool : isExpandableEffOrBool p j b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, exists_eq_left]
    · have hcond : IsExpandableEffOr p j b :=
        (isExpandableEffOrBool_eq_true_iff p j b).mp hbool
      simp only [↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and]
      change (p.eval Unbounded.interpretation x j == b) = true ↔ _
      rw [eval_effOr p x j b hcond.op_ne_not hcond.isEffOr]
      refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨item, ⟨a, hmem⟩, hev⟩ => ?_⟩
      · obtain ⟨item, hmem, hev⟩ :=
          (evalStripped_iff_mem_expandEffOrAux x fuel _).mp ha
        exact ⟨item, ⟨a, hmem⟩, hev⟩
      · exact ⟨a, (evalStripped_iff_mem_expandEffOrAux x fuel _).mpr ⟨item, hmem, hev⟩⟩

private theorem mem_expandEffOrAux_props :
    ∀ (fuel : ℕ) {nd item : (Fin n × Bool) ⊕ (Fin g × Bool)} {D : ℕ},
      strippedRank nd ≤ fuel →
      IsDepthBoundedNode p nd D 3 true →
      D ≤ 3 →
      item ∈ expandEffOrAux p fuel nd →
      ∀ j' b', item = Sum.inr (j', b') →
        PolarizedGateProp p j' b' true 1 ∨ PolarizedGateProp p j' b' false 2
  | 0, Sum.inl _, _, _, _, _, _, hmem, _, _, hitem => by
    subst hitem
    simp [expandEffOrAux] at hmem
  | 0, Sum.inr _, _, _, hfuel, _, _, _, _, _, _ => by simp [strippedRank] at hfuel
  | _ + 1, Sum.inl _, _, _, _, _, _, hmem, _, _, hitem => by
    subst hitem
    simp [expandEffOrAux] at hmem
  | fuel + 1, Sum.inr (j, b), item, D, hfuel, hnd, hD, hmem, j', b', hitem => by
    subst hitem
    obtain ⟨hne, hjD, hD3⟩ := hnd.of_inr j b rfl
    dsimp only [expandEffOrAux] at hmem
    cases hbool : isExpandableEffOrBool p j b
    · simp only [hbool, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Sum.inr.injEq,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      cases hor : isEffOrOp (p.lines j').op b'
      · refine Or.inr ⟨hne, hor, ?_⟩
        by_cases h3 : D = 3
        · rw [hD3 h3] at hor
          cases hor
        · omega
      · refine Or.inl ⟨hne, hor, ?_⟩
        by_contra hgt1
        have hexp : IsExpandableEffOr p j' b' := ⟨hne, hor, by omega⟩
        have ht := (isExpandableEffOrBool_eq_true_iff p j' b').mpr hexp
        rw [hbool] at ht
        cases ht
    · simp only [hbool, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and] at hmem
      obtain ⟨a, hmem_a⟩ := hmem
      refine mem_expandEffOrAux_props fuel
        ((strippedRank_stripNot_le p j a _).trans (Nat.le_of_succ_le_succ hfuel)) (D := 2)
        ⟨fun k c hkc => ?_⟩ (by decide) hmem_a j' b' rfl
      obtain ⟨hkne, hkd⟩ := child_stripNot_props p hne (hjD.trans hD) a _ hkc
      exact ⟨hkne, hkd, fun h23 => by omega⟩

/-- Dual fuel-indexed expansion of an effective `AND` gate of `andOrCost`-depth `≤ 2`. -/
private def expandEffAndAux :
    ℕ → (Fin n × Bool) ⊕ (Fin g × Bool) → List ((Fin n × Bool) ⊕ (Fin g × Bool))
  | 0, nd => [nd]
  | _ + 1, Sum.inl lit => [Sum.inl lit]
  | fuel + 1, Sum.inr (j, b) =>
    if (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = false then
      (List.finRange (p.lines j).op.arity).flatMap fun a =>
        expandEffAndAux fuel (stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b))
    else
      [Sum.inr (j, b)]

private theorem evalStripped_iff_forall_expandEffAndAux (x : BitString n) :
    ∀ (fuel : ℕ) (nd : (Fin n × Bool) ⊕ (Fin g × Bool)),
      evalStripped p x nd = true ↔
        ∀ sub ∈ expandEffAndAux p fuel nd, evalStripped p x sub = true
  | 0, nd => by simp [expandEffAndAux]
  | _ + 1, Sum.inl lit => by
    simp only [expandEffAndAux, List.mem_singleton, forall_eq]
  | fuel + 1, Sum.inr (j, b) => by
    dsimp only [expandEffAndAux]
    by_cases hcond : (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = false
    · rw [ite_eq_left hcond]
      simp only [List.mem_flatMap, List.mem_finRange, true_and]
      change (p.eval Unbounded.interpretation x j == b) = true ↔ _
      rw [eval_effAnd p x j b hcond.1 hcond.2]
      refine ⟨fun hall sub ⟨a, hmem⟩ => ?_, fun hall a => ?_⟩
      · exact (evalStripped_iff_forall_expandEffAndAux x fuel _).mp (hall a) sub hmem
      · exact (evalStripped_iff_forall_expandEffAndAux x fuel _).mpr
          fun sub hmem => hall sub ⟨a, hmem⟩
    · rw [ite_eq_right hcond]
      simp only [List.mem_singleton, forall_eq]

private theorem mem_expandEffAndAux_props :
    ∀ (fuel : ℕ) {nd sub : (Fin n × Bool) ⊕ (Fin g × Bool)} {D : ℕ},
      strippedRank nd ≤ fuel →
      IsDepthBoundedNode p nd D 2 false →
      D ≤ 2 →
      sub ∈ expandEffAndAux p fuel nd →
      IsDepthOneEffOrLeaf p sub
  | 0, Sum.inl _, _, _, _, _, _, hmem => ⟨fun _ _ hsub => by
      subst hsub
      simp [expandEffAndAux] at hmem⟩
  | 0, Sum.inr _, _, _, hfuel, _, _, _ => by simp [strippedRank] at hfuel
  | _ + 1, Sum.inl _, _, _, _, _, _, hmem => ⟨fun _ _ hsub => by
      subst hsub
      simp [expandEffAndAux] at hmem⟩
  | fuel + 1, Sum.inr (j, b), sub, D, hfuel, hnd, hD, hmem => by
    obtain ⟨hne, hjD, hD2⟩ := hnd.of_inr j b rfl
    dsimp only [expandEffAndAux] at hmem
    by_cases hcond : (p.lines j).op ≠ .not ∧ isEffOrOp (p.lines j).op b = false
    · rw [ite_eq_left hcond] at hmem
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hmem
      obtain ⟨a, hmem_a⟩ := hmem
      refine mem_expandEffAndAux_props fuel
        ((strippedRank_stripNot_le p j a _).trans (Nat.le_of_succ_le_succ hfuel)) (D := 1)
        ⟨fun k c hkc => ?_⟩ (by decide) hmem_a
      obtain ⟨hkne, hkd⟩ := child_stripNot_props p hne (hjD.trans hD) a _ hkc
      exact ⟨hkne, hkd, fun h12 => by omega⟩
    · rw [ite_eq_right hcond] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      refine ⟨fun j' b' hsub => ?_⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      have hor : isEffOrOp (p.lines j).op b = true := by
        cases h' : isEffOrOp (p.lines j).op b
        · exact False.elim (hcond ⟨hne, h'⟩)
        · rfl
      have hd1 : p.depthsWith Unbounded.andOrCost j ≤ 1 := by
        by_cases h2 : D = 2
        · rw [hD2 h2] at hor
          cases hor
        · omega
      exact ⟨hne, hor, hd1⟩

/-- Every single input literal is a co-biclique clause under a split input map. -/
private theorem exists_coBiclique_of_literal {m : ℕ}
    {inp : BitString m → BitString m → BitString n} {isLeftCoord : Fin n → Bool}
    (hsplit : IsSplitInput inp isLeftCoord) (lit : Fin n × Bool) :
    ∃ cl : Cslib.CoBicliqueClause (BitString m) (BitString m),
      ∀ u v : BitString m,
        evalStripped p (inp u v) (Sum.inl lit) = true ↔ u ∈ cl.rowSet ∨ v ∈ cl.colSet := by
  rcases lit with ⟨i, b⟩
  by_cases hl : isLeftCoord i = true
  · refine ⟨⟨{u | inp u (fun _ => false) i = b}, ∅⟩, fun u v => ?_⟩
    simp only [evalStripped, beq_iff_eq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, or_false]
    rw [hsplit.left_indep i u v (fun _ => false) hl]
  · have hr : isLeftCoord i = false := Bool.eq_false_iff.mpr hl
    refine ⟨⟨∅, {v | inp (fun _ => false) v i = b}⟩, fun u v => ?_⟩
    simp only [evalStripped, beq_iff_eq, Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_or]
    rw [hsplit.right_indep i u (fun _ => false) v hr]

/-- Every depth-`≤ 1` effective `OR` gate or literal is a single co-biclique on `U × V` whenever
each coordinate of `inp u v` depends solely on `u` or solely on `v`. -/
private theorem exists_coBiclique_of_depthOne_effOr {m : ℕ}
    {inp : BitString m → BitString m → BitString n} {isLeftCoord : Fin n → Bool}
    (hsplit : IsSplitInput inp isLeftCoord)
    (item : (Fin n × Bool) ⊕ (Fin g × Bool)) (hitem : IsDepthOneEffOrLeaf p item) :
    ∃ cl : Cslib.CoBicliqueClause (BitString m) (BitString m),
      ∀ u v : BitString m,
        evalStripped p (inp u v) item = true ↔ u ∈ cl.rowSet ∨ v ∈ cl.colSet := by
  cases item with
  | inl lit => exact exists_coBiclique_of_literal p hsplit lit
  | inr jb =>
    rcases jb with ⟨j, b⟩
    have hj := hitem.of_inr j b rfl
    have hch_lit : ∀ a : Fin (p.lines j).op.arity,
        ∃ lit : Fin n × Bool,
          stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b) = Sum.inl lit := by
      intro a
      cases hsn : stripNot p ((p.lines j).wires a) (childPolOp (p.lines j).op b) with
      | inl lit => exact ⟨lit, rfl⟩
      | inr kc =>
        have hprops := stripNot_gate_props p _ _ hsn
        have hcost := Unbounded.andOrCost_eq_one_of_ne_not hj.op_ne_not
        have hadd := p.wireDepthsWith_lines_add_le Unbounded.andOrCost j a
        have hkcost := p.cost_le_depthsWith Unbounded.andOrCost kc.1
        have hkc1 := Unbounded.andOrCost_eq_one_of_ne_not hprops.op_ne_not
        have hj1 := hj.depth_le
        have hkd := hprops.depth_le
        omega
    choose chLit hchLit using hch_lit
    choose clCh hclCh using fun a => exists_coBiclique_of_literal p hsplit (chLit a)
    refine ⟨⟨{u | ∃ a, u ∈ (clCh a).rowSet}, {v | ∃ a, v ∈ (clCh a).colSet}⟩, fun u v => ?_⟩
    change (p.eval Unbounded.interpretation (inp u v) j == b) = true ↔ _
    rw [eval_effOr p (inp u v) j b hj.op_ne_not hj.isEffOr]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha⟩
      rw [hchLit a, hclCh a u v] at ha
      rcases ha with hl | hr
      · exact Or.inl ⟨a, hl⟩
      · exact Or.inr ⟨a, hr⟩
    · rintro (⟨a, hl⟩ | ⟨a, hr⟩)
      · refine ⟨a, ?_⟩
        rw [hchLit a, hclCh a u v]
        exact Or.inl hl
      · refine ⟨a, ?_⟩
        rw [hchLit a, hclCh a u v]
        exact Or.inr hr

/-- Any depth-`≤ 2` effective `AND` gate in an `S`-gate unbounded circuit evaluates equivalently to
a conjunction of at most `S + 2` co-biclique clauses on `(u, v)`. -/
private theorem exists_starTerm_of_depthTwo_effAnd {m : ℕ}
    {inp : BitString m → BitString m → BitString n} {isLeftCoord : Fin n → Bool}
    (hsplit : IsSplitInput inp isLeftCoord)
    (j : Fin g) (hne : (p.lines j).op ≠ .not) (hj2 : p.depthsWith Unbounded.andOrCost j ≤ 2) :
    ∃ t : List (Cslib.CoBicliqueClause (BitString m) (BitString m)),
      t.length ≤ g + 2 ∧
      ∀ u v, evalStripped p (inp u v) (Sum.inr (j, !effOrPol (p.lines j).op)) = true ↔
        ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet := by
  classical
  -- Step 1: Expand all nested effective-`AND` gates down to literals and depth-`≤ 1` `OR` gates.
  have hand : isEffOrOp (p.lines j).op (!effOrPol (p.lines j).op) = false := by
    cases hop : (p.lines j).op <;> simp_all [isEffOrOp, effOrPol]
  let ndB : (Fin n × Bool) ⊕ (Fin g × Bool) := Sum.inr (j, !effOrPol (p.lines j).op)
  let subs := expandEffAndAux p (strippedRank ndB) ndB
  have hsubs_prop : ∀ sub ∈ subs, IsDepthOneEffOrLeaf p sub := fun sub hsub =>
    mem_expandEffAndAux_props p (strippedRank ndB) le_rfl (D := 2)
      ⟨fun k c hkc => by
        simp only [ndB, Sum.inr.injEq, Prod.mk.injEq] at hkc
        rcases hkc with ⟨rfl, rfl⟩
        exact ⟨hne, hj2, fun _ => hand⟩⟩ le_rfl hsub
  -- Step 2: Collapse all left/right literals into two clauses and deduplicate gate clauses.
  let litX : Set (BitString m) :=
    {u | ∀ i b, Sum.inl (i, b) ∈ subs → isLeftCoord i = true → inp u (fun _ => false) i = b}
  let litY : Set (BitString m) :=
    {v | ∀ i b, Sum.inl (i, b) ∈ subs → isLeftCoord i = false → inp (fun _ => false) v i = b}
  let subGates : List (Fin g) :=
    (List.finRange g).filter fun j' => decide (Sum.inr (j', effOrPol (p.lines j').op) ∈ subs)
  have hgate_cl : ∀ j' : Fin g, Sum.inr (j', effOrPol (p.lines j').op) ∈ subs →
      ∃ cl : Cslib.CoBicliqueClause (BitString m) (BitString m),
        ∀ u v, evalStripped p (inp u v) (Sum.inr (j', effOrPol (p.lines j').op)) = true ↔
          u ∈ cl.rowSet ∨ v ∈ cl.colSet := fun j' hmem =>
    exists_coBiclique_of_depthOne_effOr p hsplit _ (hsubs_prop _ hmem)
  let clOfGate (j' : Fin g) : Cslib.CoBicliqueClause (BitString m) (BitString m) :=
    if h : Sum.inr (j', effOrPol (p.lines j').op) ∈ subs then Classical.choose (hgate_cl j' h)
    else ⟨Set.univ, Set.univ⟩
  let t : List (Cslib.CoBicliqueClause (BitString m) (BitString m)) :=
    ⟨litX, ∅⟩ :: ⟨∅, litY⟩ :: subGates.map clOfGate
  refine ⟨t, ?_, fun u v => ?_⟩
  · simp only [t, List.length_cons, List.length_map]
    have hlen : subGates.length ≤ g :=
      (List.length_filter_le _ _).trans_eq List.length_finRange
    omega
  · -- Step 3: Verify equivalence between `ndB` and the conjunction over `t`.
    rw [evalStripped_iff_forall_expandEffAndAux p (inp u v) (strippedRank ndB) ndB]
    simp only [t, List.mem_cons, List.mem_map, forall_eq_or_imp, Set.mem_empty_iff_false,
      or_false, false_or]
    constructor
    · intro hall
      refine ⟨fun i b hmem hl => ?_, fun i b hmem hr => ?_, fun cl ⟨j', hj'mem, hcl_eq⟩ => ?_⟩
      · have hev := hall (Sum.inl (i, b)) hmem
        simp only [evalStripped, beq_iff_eq] at hev
        rwa [hsplit.left_indep i u (fun _ => false) v hl]
      · have hev := hall (Sum.inl (i, b)) hmem
        simp only [evalStripped, beq_iff_eq] at hev
        rwa [hsplit.right_indep i (fun _ => false) u v hr]
      · rw [← hcl_eq]
        simp only [subGates, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hj'mem
        dsimp only [clOfGate]
        rw [dite_eq_left hj'mem]
        exact (Classical.choose_spec (hgate_cl j' hj'mem) u v).mp (hall _ hj'mem)
    · rintro ⟨hX, hY, hG⟩ sub hsub
      cases sub with
      | inl lit =>
        rcases lit with ⟨i, b⟩
        simp only [evalStripped, beq_iff_eq]
        cases hl : isLeftCoord i
        · rw [hsplit.right_indep i u (fun _ => false) v hl]
          exact hY i b hsub hl
        · rw [hsplit.left_indep i u v (fun _ => false) hl]
          exact hX i b hsub hl
      | inr jb' =>
        rcases jb' with ⟨j', b'⟩
        have hj' := (hsubs_prop _ hsub).of_inr j' b' rfl
        have hb'_eq : b' = effOrPol (p.lines j').op :=
          eq_effOrPol_of_isEffOr hj'.op_ne_not hj'.isEffOr
        subst hb'_eq
        have hj'mem : j' ∈ subGates := by
          simp only [subGates, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact hsub
        have hcl := hG (clOfGate j') ⟨j', hj'mem, rfl⟩
        dsimp only [clOfGate] at hcl
        rw [dite_eq_left hsub] at hcl
        exact (Classical.choose_spec (hgate_cl j' hsub) u v).mpr hcl

/-- Combine all depth-`≤ 1` effective-OR leaves in `leaves` into at most one single-clause star
term whose union equals the disjunction of those leaves. -/
private theorem exists_starTerm_of_depthOne_effOr_leaves {m : ℕ}
    {inp : BitString m → BitString m → BitString n} {isLeftCoord : Fin n → Bool}
    (hsplit : IsSplitInput inp isLeftCoord)
    (leaves : List ((Fin n × Bool) ⊕ (Fin g × Bool))) :
    ∃ termA : List (List (Cslib.CoBicliqueClause (BitString m) (BitString m))),
      (termA.map fun t => 1 + t.length).sum ≤ 2 ∧
      ∀ u v, (∃ t ∈ termA, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet) ↔
        ∃ item ∈ leaves, IsDepthOneEffOrLeaf p item ∧ evalStripped p (inp u v) item = true := by
  classical
  have hcl : ∀ item : {it // it ∈ leaves ∧ IsDepthOneEffOrLeaf p it},
      ∃ cl : Cslib.CoBicliqueClause (BitString m) (BitString m),
        ∀ u v, evalStripped p (inp u v) item.val = true ↔ u ∈ cl.rowSet ∨ v ∈ cl.colSet :=
    fun item => exists_coBiclique_of_depthOne_effOr p hsplit item.val item.property.2
  choose clA hclA using hcl
  let singleA : List (Cslib.CoBicliqueClause (BitString m) (BitString m)) :=
    [{ rowSet := {u | ∃ it : {it // it ∈ leaves ∧ IsDepthOneEffOrLeaf p it}, u ∈ (clA it).rowSet}
       colSet := {v | ∃ it : {it // it ∈ leaves ∧ IsDepthOneEffOrLeaf p it}, v ∈ (clA it).colSet} }]
  refine ⟨if Nonempty {it // it ∈ leaves ∧ IsDepthOneEffOrLeaf p it} then [singleA] else [],
    ?_, fun u v => ?_⟩
  · split_ifs
    · simp [singleA]
    · simp
  · constructor
    · rintro ⟨t, ht, hall⟩
      by_cases hne : Nonempty {it // it ∈ leaves ∧ IsDepthOneEffOrLeaf p it}
      · simp only [hne, ↓reduceIte, List.mem_singleton] at ht
        subst ht
        rcases hall _ (List.mem_singleton_self _) with ⟨it, hl⟩ | ⟨it, hr⟩
        · exact ⟨it.val, it.property.1, it.property.2, (hclA it u v).mpr (Or.inl hl)⟩
        · exact ⟨it.val, it.property.1, it.property.2, (hclA it u v).mpr (Or.inr hr)⟩
      · simp only [hne, ↓reduceIte] at ht
        nomatch ht
    · rintro ⟨item, hmem, hA, hev⟩
      have hne : Nonempty {it // it ∈ leaves ∧ IsDepthOneEffOrLeaf p it} := ⟨⟨item, hmem, hA⟩⟩
      refine ⟨singleA, by simp only [hne, ↓reduceIte, List.mem_singleton], fun c hc => ?_⟩
      simp only [singleA, List.mem_singleton] at hc
      subst hc
      rcases (hclA ⟨item, hmem, hA⟩ u v).mp hev with hl | hr
      · exact Or.inl ⟨⟨item, hmem, hA⟩, hl⟩
      · exact Or.inr ⟨⟨item, hmem, hA⟩, hr⟩

end ProgramProps

/-- Choose the selector bit `sel` so the stripped output of a self-dual depth-`≤ 3` circuit
computing `sel != A u v` is a literal or an effective `OR` gate of `andOrCost`-depth `≤ 3`. -/
private theorem exists_selfDual_effOrRoot {n m : ℕ}
    (A : Matrix (BitString m) (BitString m) Bool)
    (inp : Bool → BitString m → BitString m → BitString n)
    (C : Circuit Unbounded.signature n 1)
    (hdepth : C.depthWith Unbounded.andOrCost ≤ 3)
    (hcomp : ∀ sel u v, C.eval Unbounded.interpretation (inp sel u v) 0 = (sel != A u v)) :
    ∃ (sel : Bool) (root : (Fin n × Bool) ⊕ (Fin C.size × Bool)),
      (∀ u v, evalStripped C.program (inp sel u v) root = A u v) ∧
      (∀ j b, root = Sum.inr (j, b) → PolarizedGateProp C.program j b true 3) := by
  have houtD : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ 3 :=
    (C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hdepth
  have hev_false {r} (hr : stripNot C.program (C.outputs 0) true = r) :
      ∀ u v, evalStripped C.program (inp false u v) r = A u v := fun u v => by
    have hev := hr ▸ eval_stripNot C.program (inp false u v) (C.outputs 0) true
    have htr :
        C.program.trace Unbounded.interpretation (inp false u v) (C.outputs 0) = A u v := by
      simpa only [Circuit.eval, Function.comp_apply, Bool.false_bne] using hcomp false u v
    simpa only [htr, beq_true] using hev
  cases hsn : stripNot C.program (C.outputs 0) true with
  | inl lit => exact ⟨false, Sum.inl lit, hev_false hsn, fun _ _ hc => nomatch hc⟩
  | inr jb =>
    rcases jb with ⟨j₀, b₀⟩
    have hprops := stripNot_gate_props C.program _ _ hsn
    have hprop_inr (b' : Bool) (hor : isEffOrOp (C.program.lines j₀).op b' = true) :
        ∀ j b, (Sum.inr (j₀, b') : (Fin n × Bool) ⊕ (Fin C.size × Bool)) = Sum.inr (j, b) →
          PolarizedGateProp C.program j b true 3 := fun j b hc => by
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨hprops.op_ne_not, hor, hprops.depth_le.trans houtD⟩
    by_cases hor₀ : isEffOrOp (C.program.lines j₀).op b₀ = true
    · exact ⟨false, Sum.inr (j₀, b₀), hev_false hsn, hprop_inr b₀ hor₀⟩
    · have hne₀ := hprops.op_ne_not
      have hor_flip : isEffOrOp (C.program.lines j₀).op (!b₀) = true := by
        cases hop : (C.program.lines j₀).op <;> simp_all [isEffOrOp]
      have hev_true :
          ∀ u v, evalStripped C.program (inp true u v) (Sum.inr (j₀, !b₀)) = A u v := fun u v => by
        have hev := hsn ▸ eval_stripNot C.program (inp true u v) (C.outputs 0) true
        have htr :
            C.program.trace Unbounded.interpretation (inp true u v) (C.outputs 0) = !A u v := by
          simpa only [Circuit.eval, Function.comp_apply, Bool.true_bne] using hcomp true u v
        simp only [evalStripped, htr, beq_true] at hev ⊢
        revert hev
        cases C.program.eval Unbounded.interpretation (inp true u v) j₀ <;>
          cases b₀ <;> cases A u v <;> decide
      exact ⟨true, Sum.inr (j₀, !b₀), hev_true, hprop_inr (!b₀) hor_flip⟩

private theorem starCover_append_cost_le {U V : Type*} {S : ℕ}
    (termA : List (List (Cslib.CoBicliqueClause U V)))
    (kindBGates : List (Fin S))
    (termOfGateB : Fin S → List (Cslib.CoBicliqueClause U V))
    (hcostA : (termA.map fun t => 1 + t.length).sum ≤ 2)
    (hB_len : kindBGates.length ≤ S)
    (htermB : ∀ j : Fin S, 1 + (termOfGateB j).length ≤ S + 3) :
    ((termA ++ kindBGates.map termOfGateB).map fun t => 1 + t.length).sum ≤ (S + 2) ^ 2 := by
  have hcostB : ∀ l : List (Fin S),
      ((l.map termOfGateB).map fun t => 1 + t.length).sum ≤ l.length * (S + 3) := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have := htermB j
      omega
  calc ((termA ++ kindBGates.map termOfGateB).map fun t => 1 + t.length).sum
      = (termA.map fun t => 1 + t.length).sum +
          ((kindBGates.map termOfGateB).map fun t => 1 + t.length).sum := by
        simp only [List.map_append, List.sum_append]
    _ ≤ 2 + kindBGates.length * (S + 3) := Nat.add_le_add hcostA (hcostB kindBGates)
    _ ≤ 2 + S * (S + 3) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hB_len) 2
    _ ≤ (S + 2) ^ 2 := by nlinarith

/-- Key DAG bound: if `C : Circuit Unbounded.signature n 1` (`C.depthWith andOrCost ≤ 3`) computes
a selector-switched wrapper around `A`, then `bipartiteStarCoverCost A ≤ (C.size + 2) ^ 2`. -/
theorem starCoverCost_le_sq_of_depthThree_selfDual {n m : ℕ}
    (A : Matrix (BitString m) (BitString m) Bool)
    (inp : Bool → BitString m → BitString m → BitString n)
    (isLeftCoord : Fin n → Bool)
    (hsplit : ∀ sel, IsSplitInput (inp sel) isLeftCoord)
    (C : Circuit Unbounded.signature n 1)
    (hdepth : C.depthWith Unbounded.andOrCost ≤ 3)
    (hcomp : ∀ sel u v, C.eval Unbounded.interpretation (inp sel u v) 0 = (sel != A u v)) :
    Cslib.bipartiteStarCoverCost A ≤ (C.size + 2) ^ 2 := by
  classical
  let p := C.program
  let S := C.size
  -- Step 1: Fix `sel` so the stripped output is an effective `OR` root, then expand top `OR`s.
  obtain ⟨sel, root, hroot_eval, hroot_props⟩ :=
    exists_selfDual_effOrRoot A inp C hdepth hcomp
  let leaves := expandEffOrAux p (strippedRank root) root
  -- Step 2: Collapse all depth-`≤ 1` `OR` leaves into `termA`, and convert depth-`≤ 2` `AND`s.
  obtain ⟨termA, hcostA, htermA_iff⟩ :=
    exists_starTerm_of_depthOne_effOr_leaves p (hsplit sel) leaves
  let kindBGates : List (Fin S) :=
    (List.finRange S).filter fun j =>
      decide (Sum.inr (j, !effOrPol (p.lines j).op) ∈ leaves ∧
        (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ 2)
  let htermB_build (j : Fin S) (hne : (p.lines j).op ≠ .not)
      (hj2 : p.depthsWith Unbounded.andOrCost j ≤ 2) :=
    exists_starTerm_of_depthTwo_effAnd p (hsplit sel) j hne hj2
  let termOfGateB (j : Fin S) : List (Cslib.CoBicliqueClause (BitString m) (BitString m)) :=
    if h : (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ 2 then
      Classical.choose (htermB_build j h.1 h.2)
    else [⟨∅, ∅⟩]
  let terms := termA ++ kindBGates.map termOfGateB
  -- Step 3: Verify `terms` is a two-level star cover of `A` and bound its total cost.
  have hcov : Cslib.IsBipartiteStarCover A terms := by
    intro u v
    rw [← hroot_eval u v,
      evalStripped_iff_mem_expandEffOrAux p (inp sel u v) (strippedRank root) root]
    simp only [terms, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨item, hmem, hev⟩
      cases item with
      | inl lit =>
        have hleaf : IsDepthOneEffOrLeaf p (Sum.inl lit) := ⟨fun _ _ hc => nomatch hc⟩
        obtain ⟨t, ht, hall⟩ := (htermA_iff u v).mpr ⟨Sum.inl lit, hmem, hleaf, hev⟩
        exact ⟨t, Or.inl ht, hall⟩
      | inr jb =>
        rcases jb with ⟨j, b⟩
        have hroot_bdd : IsDepthBoundedNode p root 3 3 true :=
          ⟨fun j₀ b₀ h0 =>
            let hg := hroot_props j₀ b₀ h0
            ⟨hg.op_ne_not, hg.depth_le, fun _ => hg.isEffOr⟩⟩
        rcases mem_expandEffOrAux_props p (strippedRank root) le_rfl hroot_bdd le_rfl
            hmem j b rfl with hOr1 | hAnd2
        · have hleaf : IsDepthOneEffOrLeaf p (Sum.inr (j, b)) := ⟨fun j' b' hc => by
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩
            exact hOr1⟩
          obtain ⟨t, ht, hall⟩ := (htermA_iff u v).mpr ⟨Sum.inr (j, b), hmem, hleaf, hev⟩
          exact ⟨t, Or.inl ht, hall⟩
        · have hb_eq : b = !effOrPol (p.lines j).op :=
            eq_not_effOrPol_of_isEffAnd hAnd2.op_ne_not hAnd2.isEffOr
          subst hb_eq
          have hjB : j ∈ kindBGates := by
            simp only [kindBGates, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact ⟨hmem, hAnd2.op_ne_not, hAnd2.depth_le⟩
          refine ⟨termOfGateB j, Or.inr ⟨j, hjB, rfl⟩, ?_⟩
          have hcond : (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ 2 :=
            ⟨hAnd2.op_ne_not, hAnd2.depth_le⟩
          dsimp only [termOfGateB]
          rw [dite_eq_left hcond]
          exact ((Classical.choose_spec (htermB_build j hAnd2.op_ne_not hAnd2.depth_le)).2 u v).mp
            hev
    · rintro ⟨t, htA | ⟨j, hjB, rfl⟩, hall⟩
      · obtain ⟨item, hmem, _, hev⟩ := (htermA_iff u v).mp ⟨t, htA, hall⟩
        exact ⟨item, hmem, hev⟩
      · simp only [kindBGates, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hjB
        obtain ⟨hmem, hne, hd2⟩ := hjB
        have hcond : (p.lines j).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost j ≤ 2 := ⟨hne, hd2⟩
        dsimp only [termOfGateB] at hall
        rw [dite_eq_left hcond] at hall
        exact ⟨_, hmem, ((Classical.choose_spec (htermB_build j hne hd2)).2 u v).mpr hall⟩
  refine (Cslib.bipartiteStarCoverCost_le_of_isBipartiteStarCover hcov).trans
    (starCover_append_cost_le termA kindBGates termOfGateB hcostA
      ((List.length_filter_le _ _).trans_eq List.length_finRange)
      fun j => by
        dsimp only [termOfGateB]
        split_ifs with h
        · have := (Classical.choose_spec (htermB_build j h.1 h.2)).1
          omega
        · simp only [List.length_singleton]
          omega)

end DepthThreeDAGToStarCover

/-! ### Section 3: Selector-bit input packing and exponential size transfer -/

section SelfDualPacking

/-- Selector-bit input packing `(sel, u, v, 0…)` into `BitString n` (`n ≥ 7`, `m = (n - 1) / 2`). -/
@[expose] def selfDualInp {n : ℕ} (sel : Bool) (u v : BitString ((n - 1) / 2)) : BitString n :=
  fun idx =>
    if idx.val = 0 then sel
    else if h1 : idx.val - 1 < (n - 1) / 2 then u ⟨idx.val - 1, h1⟩
    else if h2 : idx.val - 1 - (n - 1) / 2 < (n - 1) / 2 then v ⟨idx.val - 1 - (n - 1) / 2, h2⟩
    else false

private theorem headD_ofFn_selfDualInp {n : ℕ} (hn : 0 < n) (sel : Bool)
    (u v : BitString ((n - 1) / 2)) :
    (List.ofFn (selfDualInp (n := n) sel u v)).headD false = sel := by
  cases hlist : List.ofFn (selfDualInp (n := n) sel u v) with
  | nil =>
    have hlen := congrArg List.length hlist
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  | cons b bs =>
    have hget : (List.ofFn (selfDualInp (n := n) sel u v))[0]'(List.length_ofFn ▸ hn) = b := by
      simp [hlist]
    rw [List.getElem_ofFn] at hget
    simpa only [List.headD_cons, selfDualInp, ↓reduceIte] using hget.symm

/-- Evaluating the self-dualized language slice at `selfDualInp sel u v` yields `sel != G m u v`
for every `0 < n`. -/
theorem selfDualInp_slice_eq
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool)
    {fG : List Bool → Bool}
    (hfG_iff : ∀ w, w ∈ (languageOfBipartiteFamily G : Set (List Bool)) ↔ fG w = true)
    {n : ℕ} (hn : 0 < n) (sel : Bool) (u v : BitString ((n - 1) / 2)) :
    Language.slice ({w : List Bool | (w.headD false != fG (w.drop 1)) = true} : Language Bool) n
        (selfDualInp sel u v) = (sel != G ((n - 1) / 2) u v) := by
  let m := (n - 1) / 2
  have hhead_eq : (List.ofFn (selfDualInp (n := n) sel u v)).headD false = sel :=
    headD_ofFn_selfDualInp hn sel u v
  -- Dropping the leading selector bit recovers `(u, v)` in the slice of `L_G`.
  have hfG_eq : fG ((List.ofFn (selfDualInp (n := n) sel u v)).drop 1) = G m u v := by
    rw [Bool.eq_iff_iff, ← hfG_iff, languageOfBipartiteFamily, Language.mem_ofSlices]
    have hdiv_eq : ((List.ofFn (selfDualInp (n := n) sel u v)).drop 1).length / 2 = m := by
      rw [List.length_drop, List.length_ofFn]
    rw [bipartiteFamily_congr G hdiv_eq (u := u) (v := v)]
    · intro i
      dsimp only [Fin.val_cast]
      rw [Fin.getElem_fin, List.getElem_drop, List.getElem_ofFn]
      dsimp only [selfDualInp]
      have h0 : 1 + i.val ≠ 0 := by omega
      have h1 : (1 + i.val) - 1 < m := by omega
      rw [ite_eq_right h0, dite_eq_left h1]
      congr 1
      ext
      dsimp only
      omega
    · intro j
      dsimp only [Fin.val_cast]
      rw [Fin.getElem_fin, List.getElem_drop, List.getElem_ofFn]
      have hidx_eq :
          (⟨1 + (((List.ofFn (selfDualInp (n := n) sel u v)).drop 1).length / 2 + j.val),
            by omega⟩ : Fin n) = ⟨1 + (m + j.val), by omega⟩ := by
        ext
        dsimp only
        rw [hdiv_eq]
      rw [hidx_eq]
      dsimp only [selfDualInp]
      have h0 : 1 + (m + j.val) ≠ 0 := by omega
      have hnot1 : ¬ ((1 + (m + j.val)) - 1 < m) := by omega
      have h2 : (1 + (m + j.val)) - 1 - m < m := by omega
      rw [ite_eq_right h0, dite_eq_right hnot1, dite_eq_left h2]
      congr 1
      ext
      dsimp only
      omega
  rw [Bool.eq_iff_iff,
    Language.slice_eq_true_iff (L := ({w : List Bool | (w.headD false != fG (w.drop 1)) = true} :
      Language Bool))]
  change ((List.ofFn (selfDualInp (n := n) sel u v)).headD false !=
    fG ((List.ofFn (selfDualInp (n := n) sel u v)).drop 1)) = true ↔ _
  rw [hhead_eq, hfG_eq]

/-- Arithmetic transfer converting `2 ^ (c * ⌊(n - 1) / 2⌋) < (s + 2) ^ 2` into
`2 ^ ((c / 8) * n) < s` once `5 ≤ n` and `⌈48 / c⌉₊ ≤ n`. -/
theorem starCoverCost_exp_to_circuitSize_gt {c : ℝ} {n s : ℕ} (hc : 0 < c)
    (hn5 : 5 ≤ n) (hn_ceil : ⌈(48 : ℝ) / c⌉₊ ≤ n)
    (hsc_gt : (2 : ℝ) ^ (c * (((n - 1) / 2 : ℕ) : ℝ)) < ((s + 2 : ℕ) : ℝ) ^ 2) :
    (2 : ℝ) ^ ((c / 8) * (n : ℝ)) < (s : ℝ) := by
  by_contra hle
  push Not at hle
  -- Bound `(s + 2) ^ 2 ≤ 9 * 2 ^ ((c / 4) * n)`.
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((c / 8) * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hsz2 : ((s + 2 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ ((c / 8) * (n : ℝ)) := by cast_linarith
  have hpow_sq : ((2 : ℝ) ^ ((c / 8) * (n : ℝ))) ^ 2 = (2 : ℝ) ^ ((c / 4) * (n : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hsq_le : ((s + 2 : ℕ) : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ ((c / 4) * (n : ℝ)) :=
    calc ((s + 2 : ℕ) : ℝ) ^ 2
        ≤ (3 * (2 : ℝ) ^ ((c / 8) * (n : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hsz2 2
      _ = 9 * ((2 : ℝ) ^ ((c / 8) * (n : ℝ))) ^ 2 := by ring
      _ = 9 * (2 : ℝ) ^ ((c / 4) * (n : ℝ)) := by rw [hpow_sq]
  -- Absorb the factor `9 < 2 ^ ((c / 12) * n)` using `⌈48 / c⌉₊ ≤ n` and `n ≤ 3 * ((n - 1) / 2)`.
  have h48_le : (48 : ℝ) / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_ceil)
  have h4_le : (4 : ℝ) ≤ (c / 12) * (n : ℝ) := by
    have hcn : (48 : ℝ) ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp h48_le
    linarith
  have h9_lt : (9 : ℝ) < (2 : ℝ) ^ ((c / 12) * (n : ℝ)) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    have hle16 : (16 : ℝ) ≤ (2 : ℝ) ^ ((c / 12) * (n : ℝ)) :=
      h16 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) h4_le
    linarith
  have h3m_ge_n : (n : ℝ) ≤ 3 * (((n - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 3 * ((n - 1) / 2))
  have hcm_ge : (c / 3) * (n : ℝ) ≤ c * (((n - 1) / 2 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left h3m_ge_n hc.le
    linarith
  have hpow_lt : 9 * (2 : ℝ) ^ ((c / 4) * (n : ℝ)) <
      (2 : ℝ) ^ (c * (((n - 1) / 2 : ℕ) : ℝ)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((c / 4) * (n : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    calc 9 * (2 : ℝ) ^ ((c / 4) * (n : ℝ))
        < (2 : ℝ) ^ ((c / 12) * (n : ℝ)) * (2 : ℝ) ^ ((c / 4) * (n : ℝ)) :=
          mul_lt_mul_of_pos_right h9_lt hpos
      _ = (2 : ℝ) ^ ((c / 3) * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
      _ ≤ (2 : ℝ) ^ (c * (((n - 1) / 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hcm_ge
  linarith

end SelfDualPacking

end Cslib.Circuits.Boolean
