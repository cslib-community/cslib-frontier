/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.CriticalPath
import CslibFrontier.Computability.Circuit.CutProgram
import CslibFrontier.Foundations.Combinatorics.DepthReduction
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Positivity

/-!
# Valiant's (1977) Boolean Circuit Depth Reduction and Linear-Size Log-Depth `B₂` Transfer

This file formalizes **Valiant's depth reduction for fan-in-`≤ 2` Boolean circuits** [Valiant1977],
[Jukna, Section 1.1, Lemma 1.4 & Section 11.1, Lemma 11.1][Jukna2012], applying
`Cslib.IsGrading.exists_sdiff` (`CslibFrontier.Foundations.Combinatorics.DepthReduction`) to reduce
any fan-in-`≤ 2` circuit over an arbitrary signature `σ` (covering both the full binary basis `B₂`
= `fullSignature 2 Bool` and the De Morgan basis `Boolean.signature`) to a depth-3 `OR ∘ AND ∘ OR`
alternating formula (`AltFormula n 3`) of bounded bottom clause width:

1. **Concrete fan-in-`≤ 2` depth reduction (`exists_depthThree_valiant_of_fanIn_le_two`):** for any
   `C : Circuit σ n 1` with `C.depth < 2 ^ k`, `r ≤ k`, and `0 < k`, setting
   `K := 2 ^ (2 ^ (k - r) - 1)`, there exist `B ≤ (2 * r * C.size) / k` and `F : AltFormula n 3`
   computing `C.eval I · 0` with bottom clause width at most `K` and size
   `F.size ≤ 1 + 2 ^ B * (1 + (B + 1) * 2 ^ K)`.
2. **Asymptotic `O(n)`-size `O(log n)`-depth reduction (`valiant_depth_reduction_linear_log`):**
   every language with `O(n)`-size, `O(log n)`-depth fan-in-`≤ 2` circuits admits, for every
   `ε > 0`, a constant `K` such that for all sufficiently large `n`, `L.slice n` is computed by a
   depth-3 `AltFormula n 3` with bottom fan-in `≤ ⌊n ^ ε⌋₊` and size
   `≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`.
3. **Linear-size log-depth `B₂` & De Morgan transfer criteria
   (`not_linear_size_log_depth_b2_of_depthThree_lb`,
   `not_linear_size_log_depth_deMorgan_of_depthThree_lb`):** contrapositive transfer showing that
   proving strong depth-3 `AltFormula n 3` lower bounds with bottom fan-in `n ^ ε` rules out
   simultaneous `O(n)`-size, `O(log n)`-depth (`SIZE-DEPTH(O(n), O(log n))`) circuit families over
   the full binary basis `B₂` or De Morgan basis.

## Scope

* Applies to fan-in-`≤ 2` Boolean circuits of simultaneous linear size `O(n)` and logarithmic depth
  `O(log n)` (`SIZE-DEPTH(O(n), O(log n))`). Unrestricted-depth superlinear `B₂` lower bounds are
  outside the scope of Valiant's depth-reduction transfer.

## Main definitions

* `Cslib.Circuits.Boolean.AltFormula.BottomWidthAtMost`: bottom-clause width bound for a depth-3
  `OR ∘ AND ∘ OR` alternating formula `F : AltFormula n 3`.

## Main results

* `Cslib.Circuits.Boolean.exists_depthThree_valiant_of_fanIn_le_two`: finite Valiant (1977)
  fan-in-`≤ 2` circuit-to-depth-3 reduction.
* `Cslib.Circuits.Boolean.valiant_depth_reduction_linear_log`: asymptotic `2 ^ O(n / log log n)`
  depth-3 reduction for `O(n)`-size, `O(log n)`-depth circuits.
* `Cslib.Circuits.Boolean.not_linear_size_log_depth_of_depthThree_lb`,
  `Cslib.Circuits.Boolean.not_linear_size_log_depth_b2_of_depthThree_lb`,
  `Cslib.Circuits.Boolean.not_linear_size_log_depth_deMorgan_of_depthThree_lb`: linear-size
  log-depth (`SIZE-DEPTH(O(n), O(log n))`) fan-in-`≤ 2`, `B₂`, and De Morgan lower-bound transfer
  criteria.

## References

* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Logic.PL Filter Finset

/-! ### Section 1: Bottom-width predicate and restricted `K`-CNF builder -/

/-- A depth-3 alternating formula (`OR` of `AND`s of `OR`-clauses) has **bottom width at most `w`**
when every bottom `OR`-clause contains at most `w` literals. -/
@[expose] def AltFormula.BottomWidthAtMost {n : ℕ} (F : AltFormula n 3) (w : ℕ) : Prop :=
  ∀ andBranch ∈ F, ∀ orClause ∈ andBranch, orClause.length ≤ w

section RestrictedCNF

variable {n : ℕ}

/-- Clause over the coordinates in `S` that evaluates to `false` precisely on assignments agreeing
with `a` on `S`. -/
private noncomputable def restrictedClause (S : Finset (Fin n)) (a : S → Bool) :
    AltFormula n 1 :=
  S.attach.toList.map fun i => (i.val, !a i)

/-- Extend a partial assignment `a : S → Bool` by `false` outside `S`. -/
private def extendOn (S : Finset (Fin n)) (a : S → Bool) : BitString n :=
  fun i => if hi : i ∈ S then a ⟨i, hi⟩ else false

/-- `K`-CNF over the coordinates in `S` computing a Boolean function `h` that depends only on `S`.
It emits one clause of width `#S` for each falsifying assignment on `S`. -/
private noncomputable def restrictedCNF (S : Finset (Fin n)) (h : BitString n → Bool) :
    AltFormula n 2 :=
  ((Finset.univ : Finset (S → Bool)).toList.filter fun a =>
    decide (h (extendOn S a) = false)).map (restrictedClause S)

private theorem length_mem_restrictedCNF (S : Finset (Fin n)) (h : BitString n → Bool)
    {c : AltFormula n 1} (hc : c ∈ restrictedCNF S h) : c.length = S.card := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
  simp [restrictedClause]

private theorem eval_restrictedCNF (S : Finset (Fin n)) (h : BitString n → Bool)
    (hdep : ∀ x x' : BitString n, (∀ i ∈ S, x i = x' i) → h x = h x') (x : BitString n) :
    AltFormula.eval .and (restrictedCNF S h) x = h x := by
  rw [Bool.eq_iff_iff]
  simp only [restrictedCNF, restrictedClause, AltFormula.eval, List.all_map, List.all_eq_true,
    List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq,
    Function.comp_apply, List.any_map, List.any_eq_true, Finset.mem_attach, Literal.eval,
    beq_iff_eq, Bool.eq_not_iff, ne_eq]
  refine ⟨fun hall => by_contra fun hx => ?_, fun hx a ha => by_contra fun hnot => ?_⟩
  · obtain ⟨i, hi⟩ := hall (fun j => x j.val)
      ((hdep _ x fun i hi => by simp [extendOn, hi]).trans (Bool.eq_false_iff.mpr hx))
    exact hi rfl
  · have heq := hdep x (extendOn S a) fun i hi => by
      simpa [extendOn, hi] using not_ne_iff.mp (not_exists.mp hnot ⟨i, hi⟩)
    simp_all

end RestrictedCNF

/-! ### Section 2: Concrete Valiant (1977) fan-in-`≤ 2` depth reduction -/

section ConcreteReduction

variable {σ : Signature} {U : Type*} {n g : ℕ}

/-- Cone of input coordinates influencing `Program.residualEval p I T y · w`: stops at cut wires in
`T`. -/
private def residualDep (p : Program σ n g) (T : Finset (Wire n g)) (w : Wire n g) :
    Finset (Fin n) :=
  if w ∈ T then ∅
  else
    match w with
    | .input i => {i}
    | .gate j => Finset.univ.biUnion fun a => residualDep p T ((p.lines j).wires a)
termination_by w.rank
decreasing_by exact p.rank_lt_of_lines_eq j rfl a

/-- Cone of input coordinates influencing `gateCheck p I T y · w`. -/
private def gateCheckDep (p : Program σ n g) (T : Finset (Wire n g)) :
    Wire n g → Finset (Fin n)
  | .input i => {i}
  | .gate j => Finset.univ.biUnion fun a => residualDep p T ((p.lines j).wires a)

private theorem residualDep_eq_ite (p : Program σ n g) (T : Finset (Wire n g)) (w : Wire n g) :
    residualDep p T w = if w ∈ T then ∅ else gateCheckDep p T w := by
  rw [residualDep.eq_def]
  cases w <;> rfl

private theorem residualEval_congr_on_dep (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (y : Wire n g → U) (x x' : Fin n → U) (w : Wire n g)
    (h : ∀ i ∈ gateCheckDep p T w, x i = x' i) :
    p.residualEval I T y x w = p.residualEval I T y x' w ∧
    p.gateCheck I T y x w = p.gateCheck I T y x' w := by
  refine p.wire_induction (P := fun u =>
      (∀ i ∈ gateCheckDep p T u, x i = x' i) →
        p.residualEval I T y x u = p.residualEval I T y x' u ∧
        p.gateCheck I T y x u = p.gateCheck I T y x' u)
    (fun i hi => ?_) (fun j ih hj => ?_) w h
  · have hxi : x i = x' i := hi i (Finset.mem_singleton_self i)
    refine ⟨?_, hxi⟩
    by_cases hm : Wire.input i ∈ T
    · rw [p.residualEval_of_mem _ _ _ _ hm, p.residualEval_of_mem _ _ _ _ hm]
    · rw [p.residualEval_of_notMem_input _ _ _ _ hm, p.residualEval_of_notMem_input _ _ _ _ hm, hxi]
  · have hgc : p.gateCheck I T y x (.gate j) = p.gateCheck I T y x' (.gate j) :=
      congrArg (I (p.lines j).op) (funext fun a => by
        by_cases hm : (p.lines j).wires a ∈ T
        · rw [p.residualEval_of_mem _ _ _ _ hm, p.residualEval_of_mem _ _ _ _ hm]
        · exact (ih a fun i hi => hj i (Finset.mem_biUnion.mpr
            ⟨a, Finset.mem_univ a, by rwa [residualDep_eq_ite, ite_eq_right hm]⟩)).1)
    refine ⟨?_, hgc⟩
    by_cases hm : Wire.gate j ∈ T
    · rw [p.residualEval_of_mem _ _ _ _ hm, p.residualEval_of_mem _ _ _ _ hm]
    · rw [p.residualEval_of_notMem_gate _ _ _ _ hm, p.residualEval_of_notMem_gate _ _ _ _ hm]
      exact hgc

/-- Active edge set of `C`: all edges `(line.wires a, .gate j)` entering gates of depth at most
`C.depth`. Restricting to active gates avoids dead high-depth gates while containing every wire
reachable from `C.outputs 0`. -/
private def activeEdges (C : Circuit σ n 1) : Finset (Wire n C.size × Wire n C.size) :=
  (Finset.univ.filter fun j : Fin C.size => C.program.depths j ≤ C.depth).biUnion fun j =>
    Finset.univ.image fun a : Fin (σ.Arity (C.program.lines j).op) =>
      ((C.program.lines j).wires a, Wire.gate j)

private theorem mem_activeEdges {C : Circuit σ n 1} {e : Wire n C.size × Wire n C.size} :
    e ∈ activeEdges C ↔ ∃ j : Fin C.size, C.program.depths j ≤ C.depth ∧
      ∃ a : Fin (σ.Arity (C.program.lines j).op),
        ((C.program.lines j).wires a, Wire.gate j) = e := by
  simp [activeEdges]

private theorem card_activeEdges_le (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2) (C : Circuit σ n 1) :
    (activeEdges C).card ≤ 2 * C.size := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun j _ => Finset.card_image_le.trans (by simpa using hσ _)).trans ?_
  simpa [mul_comm] using Nat.mul_le_mul_right 2
    (Finset.card_le_univ (Finset.univ.filter fun j : Fin C.size => C.program.depths j ≤ C.depth))

private theorem isGrading_activeEdges (C : Circuit σ n 1) {k : ℕ} (hk : C.depth < 2 ^ k) :
    IsGrading (activeEdges C) (2 ^ k)
      (fun w => if C.program.wireDepths w ≤ C.depth then C.program.wireDepths w else 0) := by
  refine ⟨fun w => ?_, fun e he => ?_⟩
  · dsimp only
    split_ifs <;> omega
  · obtain ⟨j, hj, a, rfl⟩ := mem_activeEdges.mp he
    have hlt := C.program.wireDepths_lines_lt j a
    simp only [Program.wireDepths_gateWire, (Nat.le_of_lt hlt).trans hj, hj, ↓reduceIte]
    exact hlt

private theorem card_dep_le_two_pow_grading (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (C : Circuit σ n 1) {F : Finset (Wire n C.size × Wire n C.size)} {D : ℕ}
    {g' : Wire n C.size → ℕ} (hg' : IsGrading (activeEdges C \ F) D g') :
    ∀ w : Wire n C.size, C.program.wireDepths w ≤ C.depth →
      (gateCheckDep C.program (F.image Prod.fst) w).card ≤ 2 ^ g' w := fun w => by
  refine C.program.wire_induction
    (P := fun u => C.program.wireDepths u ≤ C.depth →
      (gateCheckDep C.program (F.image Prod.fst) u).card ≤ 2 ^ g' u)
    (fun i _ => by simpa [gateCheckDep] using Nat.one_le_pow (g' (.input i)) 2 (by decide))
    (fun j ih hj => ?_) w
  have hper (a : Fin (σ.Arity (C.program.lines j).op)) :
      2 * (residualDep C.program (F.image Prod.fst) ((C.program.lines j).wires a)).card ≤
        2 ^ g' (.gate j) := by
    rw [residualDep_eq_ite]
    split_ifs with hmem
    · simp
    · have hlt := hg'.2 _ (Finset.mem_sdiff.mpr
        ⟨mem_activeEdges.mpr ⟨j, hj, a, rfl⟩, fun hF => hmem (Finset.mem_image.mpr ⟨_, hF, rfl⟩)⟩)
      exact (Nat.mul_le_mul_left 2
        (ih a ((Nat.le_of_lt (C.program.wireDepths_lines_lt j a)).trans hj))).trans
        ((pow_succ' 2 _).symm.le.trans (Nat.pow_le_pow_right (by decide) hlt))
  have h2 : 2 * (gateCheckDep C.program (F.image Prod.fst) (.gate j)).card ≤ 2 * 2 ^ g' (.gate j) :=
    (Nat.mul_le_mul_left 2 Finset.card_biUnion_le).trans <|
      (Finset.mul_sum _ _ _).trans_le <|
        (Finset.sum_le_sum fun a _ => hper a).trans (by simpa using hσ (C.program.lines j).op)
  omega

private theorem exists_cutWires_of_fanIn_le_two (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (C : Circuit σ n 1) {k r : ℕ} (hk : C.depth < 2 ^ k) (hr : r ≤ k) (hk_pos : 0 < k) :
    ∃ T : Finset (Wire n C.size),
      T.card ≤ (2 * r * C.size) / k ∧
      (∀ t ∈ T, C.program.wireDepths t ≤ C.depth) ∧
      ∀ w : Wire n C.size, C.program.wireDepths w ≤ C.depth →
        (gateCheckDep C.program T w).card ≤ 2 ^ (2 ^ (k - r) - 1) := by
  obtain ⟨F_cut, hF_sub, hF_card, g', hg'⟩ := (isGrading_activeEdges C hk).exists_sdiff hr
  refine ⟨F_cut.image Prod.fst, ?_, fun t ht => ?_, fun w hw => ?_⟩
  · rw [Nat.le_div_iff_mul_le hk_pos]
    have := Finset.card_image_le (f := Prod.fst) (s := F_cut)
    have := card_activeEdges_le hσ C
    nlinarith
  · obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, hj, a, rfl⟩ := mem_activeEdges.mp (hF_sub heF)
    exact (Nat.le_of_lt (C.program.wireDepths_lines_lt j a)).trans hj
  · exact (card_dep_le_two_pow_grading hσ C hg' w hw).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt (hg'.1 w)))

private theorem exists_depthThree_of_cutWires {I : Interpretation σ Bool}
    (C : Circuit σ n 1) (T : Finset (Wire n C.size)) {K : ℕ}
    (hout : (gateCheckDep C.program T (C.outputs 0)).card ≤ K)
    (hT : ∀ t : T, (gateCheckDep C.program T t.val).card ≤ K) :
    ∃ F : AltFormula n 3,
      F.BottomWidthAtMost K ∧
      AltFormula.size F ≤ 1 + 2 ^ T.card * (1 + (T.card + 1) * 2 ^ K) ∧
      (∀ x : BitString n, AltFormula.eval .or F x = C.eval I x 0) := by
  let ext (y : T → Bool) : Wire n C.size → Bool := fun u => if h : u ∈ T then y ⟨u, h⟩ else false
  let specs (y : T → Bool) : List (Finset (Fin n) × (BitString n → Bool)) :=
    (gateCheckDep C.program T (C.outputs 0),
      fun x => C.program.residualEval I T (ext y) x (C.outputs 0)) ::
    T.attach.toList.map fun t =>
      (gateCheckDep C.program T t.val, fun x => C.program.gateCheck I T (ext y) x t.val == y t)
  let branch y : AltFormula n 2 := ((specs y).map fun p => restrictedCNF p.1 p.2).flatten
  have hcard (y : T → Bool) : ∀ p ∈ specs y, p.1.card ≤ K := by
    simpa [specs, hout] using fun a ha => hT ⟨a, ha⟩
  refine ⟨(Finset.univ : Finset (T → Bool)).toList.map branch, ?_, ?_, ?_⟩
  · intro andBranch hand orClause hor
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hand
    obtain ⟨cnf, hcnf, hor'⟩ := List.mem_flatten.mp hor
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcnf
    exact (length_mem_restrictedCNF _ _ hor').le.trans (hcard y p hp)
  · change 1 + (((Finset.univ : Finset (T → Bool)).toList.map branch).map AltFormula.size).sum ≤ _
    rw [List.map_map]
    refine Nat.add_le_add_left
      ((Cslib.Tactic.CircuitBound.sum_map_le_length_mul (B := 1 + (T.card + 1) * 2 ^ K)
        fun y _ => ?_).trans_eq (by simp)) 1
    change 1 + (((specs y).map fun p => restrictedCNF p.1 p.2).flatten.map AltFormula.size).sum ≤ _
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    refine Nat.add_le_add_left
      ((Cslib.Tactic.CircuitBound.sum_map_le_length_mul (l := specs y)
        (f := fun p => ((restrictedCNF p.1 p.2).map AltFormula.size).sum) (B := 2 ^ K)
        fun p hp => (by
          simpa [restrictedCNF, AltFormula.size, List.map_map, Function.comp_def, List.map_const',
            Finset.length_toList] using
            List.length_filter_le (fun a : p.1 → Bool => decide (p.2 (extendOn p.1 a) = false))
              Finset.univ.toList :
              ((restrictedCNF p.1 p.2).map AltFormula.size).sum ≤ 2 ^ p.1.card).trans
          (Nat.pow_le_pow_right (by decide) (hcard y p hp))).trans_eq (by simp [specs, add_comm])) 1
  · intro x
    rw [Bool.eq_iff_iff]
    change (((Finset.univ : Finset (T → Bool)).toList.map branch).any fun b =>
      AltFormula.eval .and b x) = true ↔ C.program.trace I x (C.outputs 0) = true
    rw [C.program.trace_eq_iff_exists_cutAssign I T x (C.outputs 0) true, List.any_map,
      List.any_eq_true]
    have hev (y : T → Bool) : AltFormula.eval .and (branch y) x = true ↔
        (C.program.residualEval I T (ext y) x (C.outputs 0) = true ∧
         ∀ t : T, C.program.gateCheck I T (ext y) x t.val = y t) := by
      change (((specs y).map fun p => restrictedCNF p.1 p.2).flatten.all fun c =>
        AltFormula.eval .or c x) = true ↔ _
      rw [List.all_flatten]
      change (((specs y).map fun p => restrictedCNF p.1 p.2).all fun cnf =>
        AltFormula.eval .and cnf x) = true ↔ _
      simp only [specs, List.map_cons, List.all_cons, Bool.and_eq_true, List.map_map,
        List.all_map, List.all_eq_true, Finset.mem_toList, Finset.mem_attach, forall_const,
        Function.comp_apply]
      refine and_congr ?_ (forall_congr' fun t => ?_)
      · rw [eval_restrictedCNF _ _ fun _ _ hz => (residualEval_congr_on_dep _ _ _ _ _ _ _ hz).1]
      · rw [eval_restrictedCNF _ _ fun _ _ hz =>
            congrArg (· == y t) (residualEval_congr_on_dep _ _ _ _ _ _ _ hz).2, beq_iff_eq]
    simp only [Finset.mem_toList, Finset.mem_univ, true_and, Function.comp_apply, hev]
    refine ⟨fun ⟨y, hw, hcons⟩ => ⟨ext y, hw, fun t ht => by simpa [ext, ht] using hcons ⟨t, ht⟩⟩,
      fun ⟨y, hw, hcons⟩ => ⟨fun t => y t.val, ?_⟩⟩
    have hye : ∀ u ∈ T, ext (fun t => y t.val) u = y u := fun u hu => by simp [ext, hu]
    exact ⟨(C.program.residualEval_congr I T hye x _).trans hw,
      fun t => (C.program.gateCheck_congr I T hye x t.val).trans (hcons t.val t.property)⟩

/-- **Valiant (1977) finite circuit-to-depth-3 reduction** over any fan-in-`≤ 2` Boolean signature
`σ` (covering both `fullSignature 2 Bool` = `B₂` and `Boolean.signature` = De Morgan)
[Valiant1977], [Jukna, Section 11.1, Lemma 11.1][Jukna2012]. For any `C : Circuit σ n 1` with
`C.depth < 2 ^ k`, `r ≤ k`, and `0 < k`, setting `K := 2 ^ (2 ^ (k - r) - 1)`, there exist
`B ≤ (2 * r * C.size) / k` and a depth-3 `OR ∘ AND ∘ OR` formula `F : AltFormula n 3` computing
`C.eval I · 0` with bottom clause width at most `K` and
`F.size ≤ 1 + 2 ^ B * (1 + (B + 1) * 2 ^ K)`. -/
theorem exists_depthThree_valiant_of_fanIn_le_two
    {I : Interpretation σ Bool} (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (C : Circuit σ n 1) {k r : ℕ} (hk : C.depth < 2 ^ k) (hr : r ≤ k) (hk_pos : 0 < k) :
    ∃ (B : ℕ) (F : AltFormula n 3),
      B ≤ (2 * r * C.size) / k ∧
      F.BottomWidthAtMost (2 ^ (2 ^ (k - r) - 1)) ∧
      AltFormula.size F ≤ 1 + 2 ^ B * (1 + (B + 1) * 2 ^ (2 ^ (2 ^ (k - r) - 1))) ∧
      (∀ x : BitString n, AltFormula.eval .or F x = C.eval I x 0) := by
  obtain ⟨T, hB, hT_active', hK_active⟩ := exists_cutWires_of_fanIn_le_two hσ C hk hr hk_pos
  obtain ⟨F, hFw, hFsz, hFev⟩ := exists_depthThree_of_cutWires (I := I) C T
    (hK_active (C.outputs 0) (C.outputDepths_le_depth 0))
    fun t => hK_active t.val (hT_active' t.val t.property)
  exact ⟨T.card, F, hB, hFw, hFsz, hFev⟩

end ConcreteReduction

/-! ### Section 3: Asymptotic `O(n)`-size `O(log n)`-depth reduction and `B₂` transfer -/

private theorem le_two_pow_of_mul_log_le {n m q : ℕ} (hq : 4 ≤ q) (hm : max 5 (3 * q) ≤ m)
    (hn_pos : 1 ≤ n) (hlog : q * m ≤ Nat.log 2 n) (hlt : Nat.log 2 n < q * (m + 1)) :
    (2 ^ m + 2) * (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1) ≤ n := by
  have : n + 2 ≤ 4 * n := by omega
  have : Nat.log 2 (n + 2) ≤ Nat.log 2 n + 2 := by nat_log
  have hL2 : Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 ≤ 3 * q * m := by
    have := Nat.log_le_self 2 (Nat.log 2 (n + 2) + 2)
    nlinarith [le_max_left 5 (3 * q), le_max_right 5 (3 * q)]
  have hL : Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 ≤ 2 ^ m :=
    hL2.trans ((Nat.mul_le_mul_right m ((le_max_right 5 _).trans hm)).trans
      (sq m ▸ Nat.sq_le_two_pow (by omega)))
  have : 4 * m ≤ q * m := Nat.mul_le_mul_right m hq
  nat_log

private theorem valiant_size_pow_bound (B K_w : ℕ) :
    1 + 2 ^ B * (1 + (B + 1) * 2 ^ K_w) ≤ 2 ^ (2 * B + K_w + 2) := by
  nat_log

private theorem valiant_linear_log_kw_bounds {c_d' q r n : ℕ} {ε : ℝ}
    (hc_d : 1 ≤ c_d') (hq4 : 4 ≤ q) (hq_inv : ((q : ℝ)⁻¹) ≤ ε)
    (hr_pow : 6 * c_d' * q ≤ 2 ^ r)
    (hn_qm : 2 ^ (q * max 5 (3 * q)) ≤ n) (hn_r : 2 ^ (2 ^ r) ≤ n) :
    let D := c_d' * (Nat.log 2 (n + 1) + 1)
    let k := Nat.log 2 (D + 1) + 1
    let K_w := 2 ^ (2 ^ (k - r) - 1)
    let L2 := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
    r ≤ k ∧ K_w ≤ ⌊(n : ℝ) ^ ε⌋₊ ∧ L2 ≤ 2 * k ∧ (K_w + 2) * L2 ≤ n := by
  set D := c_d' * (Nat.log 2 (n + 1) + 1)
  set k := Nat.log 2 (D + 1) + 1
  set K_w := 2 ^ (2 ^ (k - r) - 1)
  set L2 := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
  have hn4 : 4 ≤ n := (by decide : 4 ≤ 2 ^ 20).trans
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hq4 (le_max_left 5 _))).trans hn_qm)
  have hlog_qm : q * max 5 (3 * q) ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn_qm
  have hlog_r : 2 ^ r ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn_r
  have hD_lo : Nat.log 2 (n + 1) + 1 ≤ D := Nat.le_mul_of_pos_left _ hc_d
  have hr_le_k : r ≤ k := Nat.le_succ_of_le (by nat_log)
  let m : ℕ := Nat.log 2 n / q
  have hlog_n1 : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by nat_log
  have hlog_ge2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn4
  have h2k_le : 2 ^ k ≤ 6 * c_d' * Nat.log 2 n := by
    have : 2 ^ k ≤ 2 * (D + 1) := by nat_log
    have : c_d' * (Nat.log 2 (n + 1) + 1) ≤ c_d' * (2 * Nat.log 2 n) :=
      Nat.mul_le_mul_left c_d' (by omega)
    dsimp only [D] at *
    nlinarith
  have hkr_le_m : 2 ^ (k - r) ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 6 * c_d')
    have hpow : 2 ^ r * 2 ^ (k - r) = 2 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hr_le_k]
    have hmul := Nat.mul_le_mul_right (2 ^ (k - r)) hr_pow
    linarith
  have hKw_le_2m : K_w ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ 1).trans hkr_le_m)
  refine ⟨hr_le_k, ?_, ?_, ?_⟩
  · have : m * q ≤ Nat.log 2 n := Nat.div_mul_le_self _ _
    have hKw_pow : K_w ^ q ≤ n :=
      (by nat_log : K_w ^ q ≤ 2 ^ Nat.log 2 n).trans (Nat.pow_log_le_self 2 (by omega))
    have hpow := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hKw_pow : (K_w : ℝ) ^ q ≤ n) (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg K_w) (by omega : q ≠ 0)] at hpow
    exact Nat.le_floor (hpow.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hq_inv))
  · have : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 := by nat_log
    have : Nat.log 2 (n + 2) + 2 ≤ 2 * (D + 1) := by omega
    have : Nat.log 2 (Nat.log 2 (n + 2) + 2) ≤ Nat.log 2 (D + 1) + 1 := by nat_log
    omega
  · have hm_ge : max 5 (3 * q) ≤ m :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hlog_qm)
    have hq_mul_lt : Nat.log 2 n < q * (m + 1) :=
      mul_comm (m + 1) q ▸ (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self m)
    exact (Nat.mul_le_mul_right L2 (Nat.add_le_add_right hKw_le_2m 2)).trans
      (le_two_pow_of_mul_log_le hq4 hm_ge (by omega)
        (by simpa [mul_comm] using Nat.div_mul_le_self (Nat.log 2 n) q) hq_mul_lt)

/-- **Valiant (1977) asymptotic depth reduction for `O(n)`-size, `O(log n)`-depth circuits:**
over any fan-in-`≤ 2` Boolean signature `σ` (`B₂` or De Morgan), every language with linear-size,
logarithmic-depth circuits admits, for every `ε > 0`, a constant `K` such that for all sufficiently
large `n`, `L.slice n` is computed by a depth-3 `OR ∘ AND ∘ OR` formula `F : AltFormula n 3` with
bottom fan-in `≤ ⌊n ^ ε⌋₊` and size `≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`
[Valiant1977], [Jukna, Section 11.1, Lemma 11.1][Jukna2012]. -/
theorem valiant_depth_reduction_linear_log
    {σ : Signature} {I : Interpretation σ Bool} (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (L : Language Bool) {c_s c_d : ℕ}
    (hC : ∀ n, ∃ C : Circuit σ n 1,
      C.Computes I (single (L.slice n)) ∧ C.size ≤ c_s * (n + 1) ∧
      C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ), ∀ᶠ n : ℕ in atTop,
      ∃ F : AltFormula n 3,
        F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
        AltFormula.size F ≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) ∧
        (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) := by
  let c_d' : ℕ := max 1 c_d
  let q : ℕ := max 4 ⌈(1 : ℝ) / ε⌉₊
  have hq4 : 4 ≤ q := le_max_left 4 _
  have hq_inv : ((q : ℝ)⁻¹) ≤ ε :=
    (inv_le_comm₀ (by positivity : (0 : ℝ) < (q : ℝ)) hε).mpr
      (one_div ε ▸ (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈(1 : ℝ) / ε⌉₊))
  let r : ℕ := Nat.clog 2 (6 * c_d' * q) + 1
  refine ⟨16 * r * c_s + 2,
    Filter.eventually_atTop.mpr ⟨max (2 ^ (q * max 5 (3 * q))) (2 ^ (2 ^ r)), fun n hn => ?_⟩⟩
  have hn_qm : 2 ^ (q * max 5 (3 * q)) ≤ n := (le_max_left _ _).trans hn
  have hn4 : 4 ≤ n := (by decide : 4 ≤ 2 ^ 20).trans
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hq4 (le_max_left 5 _))).trans hn_qm)
  let D : ℕ := c_d' * (Nat.log 2 (n + 1) + 1)
  let k : ℕ := Nat.log 2 (D + 1) + 1
  let K_w : ℕ := 2 ^ (2 ^ (k - r) - 1)
  let L2 : ℕ := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
  obtain ⟨hr_le_k, hKw_width, hL2_le_2k, hKw2_mul⟩ :
      r ≤ k ∧ K_w ≤ ⌊(n : ℝ) ^ ε⌋₊ ∧ L2 ≤ 2 * k ∧ (K_w + 2) * L2 ≤ n :=
    valiant_linear_log_kw_bounds (le_max_left 1 c_d) hq4 hq_inv (by nat_log) hn_qm
      ((le_max_right _ _).trans hn)
  obtain ⟨C, hcomp, hsz, hdep₀⟩ := hC n
  have hk_gt : C.depth < 2 ^ k := lt_of_le_of_lt
    (hdep₀.trans (Nat.mul_le_mul_right _ (le_max_right 1 c_d)))
    ((Nat.lt_succ_self D).trans (Nat.lt_pow_succ_log_self one_lt_two (D + 1)))
  obtain ⟨B, F, hB_le, hF_w, hF_sz, hF_ev⟩ :=
    exists_depthThree_valiant_of_fanIn_le_two (I := I) hσ C hk_gt hr_le_k (Nat.succ_pos _)
  have hB_mul : B * L2 ≤ 8 * r * c_s * n := by
    have hBk : B * k ≤ 2 * r * C.size := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp hB_le
    have hrC : 2 * r * C.size ≤ 2 * r * (2 * c_s * n) := Nat.mul_le_mul_left _ (by nlinarith)
    have hBL2 : B * L2 ≤ B * (2 * k) := Nat.mul_le_mul_left B hL2_le_2k
    linarith
  have hexp_le : 2 * B + K_w + 2 ≤ (16 * r * c_s + 2) * n / L2 := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < L2)]
    linarith
  refine ⟨F, fun a ha c hc => (hF_w a ha c hc).trans hKw_width,
    (hF_sz.trans (valiant_size_pow_bound B K_w)).trans (Nat.pow_le_pow_right (by decide) hexp_le),
    fun x => (hF_ev x).trans (congrFun (hcomp x) 0)⟩

/-- **General fan-in-`≤ 2` linear-size log-depth lower-bound transfer criterion (Valiant's
program):** if for some `ε > 0` and every constant `K`, infinitely many slices `L.slice n` cannot
be computed by any depth-3 `AltFormula n 3` with bottom fan-in `≤ ⌊n ^ ε⌋₊` and size
`≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`, then `L` has no `O(n)`-size,
`O(log n)`-depth circuit family over any fan-in-`≤ 2` signature `σ` [Valiant1977]. -/
theorem not_linear_size_log_depth_of_depthThree_lb
    {σ : Signature} {I : Interpretation σ Bool} (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (L : Language Bool) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ K : ℕ, ∃ᶠ n : ℕ in atTop, ∀ F : AltFormula n 3,
      F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ →
      (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) →
      2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) < AltFormula.size F) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit σ n 1,
      C.Computes I (single (L.slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) := by
  rintro ⟨c_s, c_d, hC⟩
  obtain ⟨K, hEv⟩ := valiant_depth_reduction_linear_log hσ L hC hε
  obtain ⟨n, hEx, F, hFw, hFsz, hFev⟩ := ((hlb K).and_eventually hEv).exists
  exact absurd (hEx F hFw hFev) (not_lt.mpr hFsz)

/-- **Linear-size log-depth `B₂` lower-bound transfer criterion (Valiant's program):** if for some
`ε > 0` and every constant `K`, infinitely many slices `L.slice n` cannot be computed by any
depth-3 `AltFormula n 3` with bottom fan-in `≤ ⌊n ^ ε⌋₊` and size
`≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`, then `L` has no `O(n)`-size,
`O(log n)`-depth (`SIZE-DEPTH(O(n), O(log n))`) circuit family over the full binary basis `B₂`
[Valiant1977]. -/
theorem not_linear_size_log_depth_b2_of_depthThree_lb (L : Language Bool)
    {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ K : ℕ, ∃ᶠ n : ℕ in atTop, ∀ F : AltFormula n 3,
      F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ →
      (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) →
      2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) < AltFormula.size F) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single (L.slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) :=
  not_linear_size_log_depth_of_depthThree_lb
    (fun op => by cases op <;> simp [fullSignature]) L hε hlb

/-- **Linear-size log-depth De Morgan lower-bound transfer criterion:** the same depth-3
lower-bound criterion rules out simultaneous `O(n)`-size, `O(log n)`-depth De Morgan circuit
families. -/
theorem not_linear_size_log_depth_deMorgan_of_depthThree_lb (L : Language Bool)
    {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ K : ℕ, ∃ᶠ n : ℕ in atTop, ∀ F : AltFormula n 3,
      F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ →
      (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) →
      2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) < AltFormula.size F) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit Boolean.signature n 1,
      C.Computes Boolean.interpretation (single (L.slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) :=
  not_linear_size_log_depth_of_depthThree_lb Boolean.arity_le_two L hε hlb

end Cslib.Circuits.Boolean
