/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT
import CslibFrontier.Computability.Complexity.Classes.LogSpace.TruthTableClosure
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.LogSpace

/-!
# The complement of 2SAT in nondeterministic logarithmic space

A CNF formula `φ` lies outside `Cslib.Complexity.TwoSAT` iff it has an empty clause or a clause of
width greater than two, or some variable `v` occurring in `φ` has paths `(v, true) →* (v, false)`
and `(v, false) →* (v, true)` in the implication graph `Cslib.Logic.PL.CNF.Implies`
(`Cslib.Complexity.notMem_TwoSAT_iff`), by the theorem of Aspvall, Plass and Tarjan
[AspvallPlassTarjan1979].

This module reduces `TwoSATᶜ` (encoded by `Cslib.Complexity.encCNF`) to `Cslib.Complexity.STCON`
(encoded by `Cslib.Complexity.encSTCON`) by a logspace disjunctive truth-table reduction
(`Cslib.Complexity.LogSpaceDTTReducible`):

* query `0` checks in logarithmic space whether `φ` has a clause of length `0` or `> 2`, emitting a
  trivial positive or negative `STCON` instance;
* query `i + 1` (for `i < φ.flatten.length`) builds a two-layer `STCON` instance on
  `4 * φ.flatten.length` vertices, consisting of two copies of the occurrence-indexed implication
  graph linked by a single bridge from `(v_i, false)` in layer `0` to `(v_i, false)` in layer `1`,
  asking whether `(v_i, true)` in layer `0` reaches `(v_i, true)` in layer `1`.

Closure of `NL` under logspace disjunctive truth-table reductions
(`Cslib.Complexity.LogSpaceDTTReducible.mem_NL`) and `Cslib.Complexity.STCON.mem_NL` then yield a
halting nondeterministic logarithmic-space decider for `TwoSATᶜ`.

## Main results

* `Cslib.Complexity.TwoSAT.exists_decidesInLogSpace_compl`: one nondeterministic machine decides
  the complement of `TwoSAT` in logarithmic space, every branch halting.

## References

* [C. H. Papadimitriou, *Computational Complexity*, Theorem 16.3][Papadimitriou94]
* [B. Aspvall, M. F. Plass, R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified boolean formulas*][AspvallPlassTarjan1979]
-/

public section

namespace Cslib.Complexity

namespace TwoSAT

open Cslib.Logic.PL _root_.Turing.MultiTapeTM

/-- Trivial positive `STCON` instance (`s = t = 0`). -/
private def yesSTCON : STCONInstance where
  n := 1
  adj _ _ := false
  s := 0
  t := 0

/-- Trivial negative `STCON` instance (`s = 0`, `t = 1`, no arcs). -/
private def noSTCON : STCONInstance where
  n := 2
  adj _ _ := false
  s := 0
  t := 1

private theorem yesSTCON_mem : yesSTCON ∈ STCON := .refl

private theorem noSTCON_notMem : noSTCON ∉ STCON := by
  intro h
  rcases Relation.ReflTransGen.cases_head h with h0 | ⟨_, hstep, _⟩
  · exact absurd (congrArg Fin.val h0) (by decide)
  · exact Bool.false_ne_true hstep

/-- Whether `φ` contains an empty clause or a clause of width greater than two. -/
private def hasBadClause (φ : CNF ℕ) : Bool :=
  ((List.range φ.length).map fun k =>
    let n := ((φ[k]?).getD []).length
    decide (n = 0) || decide (2 < n)).any id

private theorem hasBadClause_eq_true_iff (φ : CNF ℕ) :
    hasBadClause φ = true ↔ (∃ c ∈ φ, 2 < c.length) ∨ [] ∈ φ := by
  simp only [hasBadClause, List.any_eq_true, List.mem_map, List.mem_range, id_eq,
    exists_exists_and_eq_and, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [List.getElem?_eq_getElem hk, Option.getD_some] at h
    rcases h with h0 | h2
    · exact Or.inr (List.eq_nil_of_length_eq_zero h0 ▸ List.getElem_mem hk)
    · exact Or.inl ⟨φ[k], List.getElem_mem hk, h2⟩
  · rintro (⟨c, hc, h2⟩ | hnil)
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨k, hk, Or.inr (by simp [hk, h2])⟩
    · obtain ⟨k, hk, h0⟩ := List.mem_iff_getElem.mp hnil
      exact ⟨k, hk, Or.inl (by simp [hk, h0])⟩

/-- The literal represented by occurrence-graph vertex `u`: variable `(φ.flatten[u / 2]).1` with
polarity `decide (u % 2 = 1)`. -/
private def litOf (φ : CNF ℕ) (u : ℕ) : Literal ℕ :=
  (((φ.flatten[u / 2]?).getD (0, false)).1, decide (u % 2 = 1))

private theorem litOf_two_mul_add {φ : CNF ℕ} {i : ℕ} (hi : i < φ.flatten.length) (b : Bool) :
    litOf φ (2 * i + b.toNat) = (φ.flatten[i].1, b) := by
  have hdiv : (2 * i + b.toNat) / 2 = i := by
    cases b
    · simp
    · simp only [Bool.toNat_true]; omega
  have hmod : decide ((2 * i + b.toNat) % 2 = 1) = b := by cases b <;> simp
  simp only [litOf, hdiv, hmod, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Whether a clause `c` of length `1` or `2` contributes the implication arc `ℓ → ℓ'`. -/
private def clauseImplies (c : Clause ℕ) (ℓ ℓ' : Literal ℕ) : Bool :=
  let a := (c[0]?).getD (0, false)
  let b := (c[1]?).getD (0, false)
  (decide (c.length = 1) && decide (a = ℓ.negate) && decide (a = ℓ')) ||
    (decide (c.length = 2) &&
      ((decide (a = ℓ.negate) && decide (b = ℓ')) ||
        (decide (b = ℓ.negate) && decide (a = ℓ'))))

private theorem clauseImplies_sound {c : Clause ℕ} {ℓ ℓ' : Literal ℕ}
    (h : clauseImplies c ℓ ℓ' = true) :
    ℓ.negate ∈ c ∧ ℓ' ∈ c ∧ ∀ m ∈ c, m = ℓ.negate ∨ m = ℓ' := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, r⟩⟩⟩ <;>
    simp only [clauseImplies, List.length_nil, List.length_cons, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some, Option.getD_none,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.reduceAdd,
      List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  · omega
  · rcases h with ⟨⟨-, rfl⟩, rfl⟩ | ⟨h2, -⟩
    · exact ⟨rfl, rfl, fun m hm => Or.inl hm⟩
    · omega
  · rcases h with ⟨⟨h1, -⟩, -⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · omega
    · exact ⟨Or.inl rfl, Or.inr rfl, fun m hm => hm⟩
    · exact ⟨Or.inr rfl, Or.inl rfl, fun m hm => hm.symm⟩
  · omega

private theorem clauseImplies_complete {c : Clause ℕ} {ℓ ℓ' : Literal ℕ} (hw : c.length ≤ 2)
    (h₁ : ℓ.negate ∈ c) (h₂ : ℓ' ∈ c) (h₃ : ∀ m ∈ c, m = ℓ.negate ∨ m = ℓ') :
    clauseImplies c ℓ ℓ' = true := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, r⟩⟩⟩
  · cases h₁
  · simp only [List.mem_singleton] at h₁ h₂
    simp [clauseImplies, h₁, h₂]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    have ha := h₃ a List.mem_cons_self
    have hb := h₃ b (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [clauseImplies, List.length_cons, List.length_nil, Nat.reduceAdd,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_and]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  · simp at hw

/-- Whether some length-`1` or length-`2` clause of `φ` yields the implication arc
`litOf φ u → litOf φ w`. -/
private def impEdgeAt (φ : CNF ℕ) (u w : ℕ) : Bool :=
  ((List.range φ.length).map fun k =>
    clauseImplies ((φ[k]?).getD []) (litOf φ u) (litOf φ w)).any id

private theorem impEdgeAt_sound {φ : CNF ℕ} {u w : ℕ} (h : impEdgeAt φ u w = true) :
    φ.Implies (litOf φ u) (litOf φ w) := by
  simp only [impEdgeAt, List.any_eq_true, List.mem_map, List.mem_range, id_eq,
    exists_exists_and_eq_and] at h
  obtain ⟨k, hk, hcl⟩ := h
  rw [List.getElem?_eq_getElem hk, Option.getD_some] at hcl
  exact ⟨φ[k], List.getElem_mem hk, clauseImplies_sound hcl⟩

private theorem impEdgeAt_complete {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 2) {u w : ℕ}
    (h : φ.Implies (litOf φ u) (litOf φ w)) : impEdgeAt φ u w = true := by
  obtain ⟨c, hc, h₁, h₂, h₃⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  simp only [impEdgeAt, List.any_eq_true, List.mem_map, List.mem_range, id_eq,
    exists_exists_and_eq_and]
  exact ⟨k, hk, by simpa [hk] using clauseImplies_complete (hw _ hc) h₁ h₂ h₃⟩

/-- Adjacency predicate of the two-layer implication graph for variable occurrence `i`: two copies
of the occurrence implication graph on `V = 2 * φ.flatten.length` vertices, joined by the single
bridge edge `2 * i → V + 2 * i`. -/
private def twoLayerEdge (φ : CNF ℕ) (i u w : ℕ) : Bool :=
  let V := 2 * φ.flatten.length
  (decide (u / V = w / V) && impEdgeAt φ (u % V) (w % V)) ||
    (decide (u = 2 * i) && decide (w = V + 2 * i))

/-- Row-major adjacency matrix of the two-layer implication graph for variable occurrence `i`. -/
private def twoLayerMatrix (φ : CNF ℕ) (i : ℕ) : List Bool :=
  let N := 4 * φ.flatten.length
  (List.range (N * N)).map fun p => twoLayerEdge φ i (p / N) (p % N)

/-- Two-layer `STCON` instance testing whether the variable `v` at occurrence `i` has both
`(v, true) →* (v, false)` and `(v, false) →* (v, true)` in `φ.Implies`. -/
private def contradictionSTCON (φ : CNF ℕ) (i : ℕ) (hi : i < φ.flatten.length) :
    STCONInstance where
  n := 4 * φ.flatten.length
  adj u w := twoLayerEdge φ i u.val w.val
  s := ⟨2 * i + 1, by omega⟩
  t := ⟨2 * φ.flatten.length + (2 * i + 1), by omega⟩

private theorem contradictionSTCON_sound {φ : CNF ℕ} {i : ℕ} (hi : i < φ.flatten.length)
    (h : contradictionSTCON φ i hi ∈ STCON) :
    Relation.ReflTransGen φ.Implies (φ.flatten[i].1, true) (φ.flatten[i].1, false) ∧
      Relation.ReflTransGen φ.Implies (φ.flatten[i].1, false) (φ.flatten[i].1, true) := by
  set V := 2 * φ.flatten.length
  set v := φ.flatten[i].1
  have hV : 0 < V := by omega
  have hpos : litOf φ (2 * i + 1) = (v, true) := litOf_two_mul_add hi true
  have hneg : litOf φ (2 * i) = (v, false) := by simpa using litOf_two_mul_add hi false
  have hinv : ∀ w : Fin (4 * φ.flatten.length),
      Relation.ReflTransGen (contradictionSTCON φ i hi).Adj (contradictionSTCON φ i hi).s w →
      (w.val < V → Relation.ReflTransGen φ.Implies (v, true) (litOf φ w.val)) ∧
        (V ≤ w.val → Relation.ReflTransGen φ.Implies (v, true) (v, false) ∧
          Relation.ReflTransGen φ.Implies (v, false) (litOf φ (w.val - V))) := by
    intro w hw
    induction hw with
    | refl =>
      refine ⟨fun _ => by simpa only [contradictionSTCON, hpos] using Relation.ReflTransGen.refl,
        fun hge => by simp only [contradictionSTCON] at hge; omega⟩
    | @tail y z _ hyz ih =>
      simp only [STCONInstance.Adj, contradictionSTCON, twoLayerEdge, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hyz
      rcases hyz with ⟨hlay, hedge⟩ | ⟨hy, hz⟩
      · have himp := impEdgeAt_sound hedge
        refine ⟨fun hzlt => ?_, fun hzge => ?_⟩
        · have hylt : y.val < V :=
            (Nat.div_eq_zero_iff_lt hV).mp (hlay.trans (Nat.div_eq_of_lt hzlt))
          rw [Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt hzlt] at himp
          exact (ih.1 hylt).tail himp
        · have hyge : V ≤ y.val := Nat.le_of_not_lt fun hlt => by
            have := (Nat.div_eq_zero_iff_lt hV).mp (hlay.symm.trans (Nat.div_eq_of_lt hlt))
            omega
          rw [Nat.mod_eq_sub_mod hyge, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod hzge, Nat.mod_eq_of_lt (by omega)] at himp
          exact ⟨(ih.2 hyge).1, (ih.2 hyge).2.tail himp⟩
      · refine ⟨fun hzlt => by omega, fun _ =>
          ⟨by simpa only [hy, hneg] using ih.1 (by omega),
            (by rw [hz, Nat.add_sub_cancel_left, hneg] : litOf φ (z.val - V) = (v, false)) ▸ .refl⟩⟩
  have ht := (hinv (contradictionSTCON φ i hi).t h).2 (by simp only [contradictionSTCON]; omega)
  simpa only [contradictionSTCON, V, Nat.add_sub_cancel_left, hpos] using ht

private theorem layer_lt {m layer u : ℕ} (hl : layer < 2) (hu : u < 2 * m) :
    layer * (2 * m) + u < 4 * m := by
  rcases (by omega : layer = 0 ∨ layer = 1) with rfl | rfl <;> omega

private theorem reach_contradictionSTCON_layer {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 2)
    {i : ℕ} (hi : i < φ.flatten.length) {layer : ℕ} (hl : layer < 2)
    {ℓ ℓ' : Literal ℕ} (h : Relation.TransGen φ.Implies ℓ ℓ') :
    ∀ (u w : Fin (2 * φ.flatten.length)), litOf φ u.val = ℓ → litOf φ w.val = ℓ' →
      Relation.ReflTransGen (contradictionSTCON φ i hi).Adj
        ⟨layer * (2 * φ.flatten.length) + u.val, layer_lt hl u.isLt⟩
        ⟨layer * (2 * φ.flatten.length) + w.val, layer_lt hl w.isLt⟩ := by
  set V := 2 * φ.flatten.length
  have hstep_adj : ∀ (a b : Fin V), φ.Implies (litOf φ a.val) (litOf φ b.val) →
      (contradictionSTCON φ i hi).Adj
        ⟨layer * V + a.val, layer_lt hl a.isLt⟩
        ⟨layer * V + b.val, layer_lt hl b.isLt⟩ := by
    intro a b hab
    simp only [STCONInstance.Adj, contradictionSTCON, twoLayerEdge, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    refine Or.inl ⟨?_, ?_⟩
    · rw [Nat.mul_add_div_of_lt layer a.isLt, Nat.mul_add_div_of_lt layer b.isLt]
    · rw [Nat.mul_comm layer V, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt,
        Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      exact impEdgeAt_complete hw hab
  induction h with
  | single hab =>
    intro u w hu hw'
    exact .single (hstep_adj u w (by rwa [hu, hw']))
  | @tail m ℓ' _ hstep ih =>
    intro u w hu hw'
    have ⟨c, hc, hneg, _, _⟩ := hstep
    have hmem : m.negate ∈ φ.flatten := List.mem_flatten.mpr ⟨c, hc, hneg⟩
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
    let mid : Fin V := ⟨2 * j + m.2.toNat, by have := Bool.toNat_le m.2; omega⟩
    have hmid : litOf φ mid.val = m := by
      have hvar : φ.flatten[j].1 = m.1 :=
        (congrArg Prod.fst hj_eq).trans (by rcases m with ⟨_, _⟩; rfl)
      exact (litOf_two_mul_add hj m.2).trans (Prod.ext hvar rfl)
    exact (ih u mid hu hmid).tail (hstep_adj mid w (by rwa [hmid, hw']))

private theorem contradictionSTCON_complete {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 2)
    {i : ℕ} (hi : i < φ.flatten.length)
    (h₁ : Relation.ReflTransGen φ.Implies (φ.flatten[i].1, true) (φ.flatten[i].1, false))
    (h₂ : Relation.ReflTransGen φ.Implies (φ.flatten[i].1, false) (φ.flatten[i].1, true)) :
    contradictionSTCON φ i hi ∈ STCON := by
  let pos : Fin (2 * φ.flatten.length) := ⟨2 * i + 1, by omega⟩
  let neg : Fin (2 * φ.flatten.length) := ⟨2 * i, by omega⟩
  have hpos : litOf φ pos.val = (φ.flatten[i].1, true) := litOf_two_mul_add hi true
  have hneg : litOf φ neg.val = (φ.flatten[i].1, false) := by simpa using litOf_two_mul_add hi false
  have hp₁ := reach_contradictionSTCON_layer hw hi (layer := 0) (by decide)
    ((Relation.reflTransGen_iff_eq_or_transGen.mp h₁).resolve_left (by simp)) pos neg hpos hneg
  have hp₂ := reach_contradictionSTCON_layer hw hi (layer := 1) (by decide)
    ((Relation.reflTransGen_iff_eq_or_transGen.mp h₂).resolve_left (by simp)) neg pos hneg hpos
  have hbridge : (contradictionSTCON φ i hi).Adj
      ⟨0 * (2 * φ.flatten.length) + neg.val, layer_lt (by decide) neg.isLt⟩
      ⟨1 * (2 * φ.flatten.length) + neg.val, layer_lt (by decide) neg.isLt⟩ := by
    simp [STCONInstance.Adj, contradictionSTCON, twoLayerEdge, neg]
  simpa only [mem_STCON, contradictionSTCON, Nat.zero_mul, Nat.zero_add, Nat.one_mul, pos]
    using (hp₁.tail hbridge).trans hp₂

/-- The `k`-th `STCON` query for `φ`: query `0` tests for an empty or over-wide clause, and query
`i + 1` (`i < φ.flatten.length`) tests for a contradiction cycle through variable `φ.flatten[i].1`.
-/
private def query (φ : CNF ℕ) (k : ℕ) : STCONInstance :=
  if k = 0 then
    if hasBadClause φ then yesSTCON else noSTCON
  else if hk : k - 1 < φ.flatten.length then
    contradictionSTCON φ (k - 1) hk
  else
    noSTCON

private theorem contradictionSTCON_matrix_eq (φ : CNF ℕ) (i : ℕ) (hi : i < φ.flatten.length) :
    (contradictionSTCON φ i hi).matrix = twoLayerMatrix φ i := by
  unfold twoLayerMatrix
  set N := 4 * φ.flatten.length
  refine List.ext_getElem (by simp [contradictionSTCON, N]) fun p hp₁ _ => ?_
  have hp : p < N * N := by simpa [contradictionSTCON, N] using hp₁
  have hdiv : p / N < N := Nat.div_lt_of_lt_mul hp
  have hmod : p % N < N := Nat.mod_lt p (by omega)
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ false hp₁]
  have hget := (contradictionSTCON φ i hi).getD_matrix ⟨_, hdiv⟩ ⟨_, hmod⟩
  simpa only [contradictionSTCON, N, Nat.div_add_mod'] using hget

/-! ### Logspace computability of the query family -/

private abbrev encLit : Literal ℕ ↪ List Bool := encProd encNat encBool

@[local fun_prop]
private theorem computableInLogSpace_cnfLength {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} (hf : ComputableInLogSpace f encIn encCNF) :
    ComputableInLogSpace (fun a => (f a).length) encIn encUnary :=
  ComputableInLogSpace.listLength.comp' (hf.congr fun _ => rfl)

@[local fun_prop]
private theorem computableInLogSpace_flatten {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} (hf : ComputableInLogSpace f encIn encCNF) :
    ComputableInLogSpace (fun a => (f a).flatten) encIn (encList encLit) :=
  (ComputableInLogSpace.listFlatten encLit).comp' (hf.congr fun _ => rfl)

@[local fun_prop]
private theorem computableInLogSpace_clauseLength {α : Type} {encIn : α ↪ List Bool}
    {c : α → Clause ℕ} (hc : ComputableInLogSpace c encIn (encList encLit)) :
    ComputableInLogSpace (fun a => (c a).length) encIn encUnary :=
  ComputableInLogSpace.listLength.comp' hc

@[local fun_prop]
private theorem computableInLogSpace_clauseAt {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} {k : α → ℕ}
    (hf : ComputableInLogSpace f encIn encCNF) (hk : ComputableInLogSpace k encIn encUnary) :
    ComputableInLogSpace (fun a => ((f a)[k a]?).getD []) encIn (encList encLit) :=
  (ComputableInLogSpace.optionGetD []).comp'
    (ComputableInLogSpace.getElem?' (hf.congr fun _ => rfl) hk)

@[local fun_prop]
private theorem computableInLogSpace_litAt {α : Type} {encIn : α ↪ List Bool}
    {c : α → Clause ℕ} {k : α → ℕ}
    (hc : ComputableInLogSpace c encIn (encList encLit))
    (hk : ComputableInLogSpace k encIn encUnary) :
    ComputableInLogSpace (fun a => ((c a)[k a]?).getD (0, false)) encIn encLit :=
  (ComputableInLogSpace.optionGetD (0, false)).comp' (ComputableInLogSpace.getElem?' hc hk)

@[local fun_prop]
private theorem computableInLogSpace_litNegate {α : Type} {encIn : α ↪ List Bool}
    {f : α → Literal ℕ} (hf : ComputableInLogSpace f encIn encLit) :
    ComputableInLogSpace (fun a => (f a).negate) encIn encLit := by
  have hneg : ComputableInLogSpace (fun l : Literal ℕ => l.negate) encLit encLit := by
    have : (fun l : Literal ℕ => l.negate) = fun l : Literal ℕ => (l.1, !l.2) := by
      funext ⟨_, _⟩; rfl
    rw [this]
    logspace
  exact hneg.comp' hf

@[local fun_prop]
private theorem computableInLogSpace_litOf {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} {u : α → ℕ}
    (hf : ComputableInLogSpace f encIn encCNF) (hu : ComputableInLogSpace u encIn encUnary) :
    ComputableInLogSpace (fun a => litOf (f a) (u a)) encIn encLit := by
  logspace [litOf]

@[local fun_prop]
private theorem computableInLogSpace_clauseImplies {α : Type} {encIn : α ↪ List Bool}
    {c : α → Clause ℕ} {ℓ₁ ℓ₂ : α → Literal ℕ}
    (hc : ComputableInLogSpace c encIn (encList encLit))
    (h₁ : ComputableInLogSpace ℓ₁ encIn encLit) (h₂ : ComputableInLogSpace ℓ₂ encIn encLit) :
    ComputableInLogSpace (fun a => clauseImplies (c a) (ℓ₁ a) (ℓ₂ a)) encIn encBool := by
  have ha : ComputableInLogSpace (fun a => ((c a)[0]?).getD (0, false)) encIn encLit := by logspace
  have hb : ComputableInLogSpace (fun a => ((c a)[1]?).getD (0, false)) encIn encLit := by logspace
  have hneg : ComputableInLogSpace (fun a => (ℓ₁ a).negate) encIn encLit := by logspace
  have hlen : ComputableInLogSpace (fun a => (c a).length) encIn encUnary := by logspace
  exact (ComputableInLogSpace.bool_or
    (ComputableInLogSpace.bool_and
      (ComputableInLogSpace.bool_and (hlen.unaryEq (.const 1)) (ha.equal hneg)) (ha.equal h₂))
    (ComputableInLogSpace.bool_and (hlen.unaryEq (.const 2))
      (ComputableInLogSpace.bool_or
        (ComputableInLogSpace.bool_and (ha.equal hneg) (hb.equal h₂))
        (ComputableInLogSpace.bool_and (hb.equal hneg) (ha.equal h₂)))))

@[local fun_prop]
private theorem computableInLogSpace_hasBadClause {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} (hf : ComputableInLogSpace f encIn encCNF) :
    ComputableInLogSpace (fun a => hasBadClause (f a)) encIn encBool := by
  have hbase : ComputableInLogSpace hasBadClause encCNF encBool := by
    have hlen : ComputableInLogSpace (fun φ : CNF ℕ => φ.length) encCNF encUnary := by logspace
    have hrow : ComputableInLogSpace (fun x : CNF ℕ × ℕ =>
        let n := ((x.1[x.2]?).getD []).length
        decide (n = 0) || decide (2 < n)) (encProd encCNF encUnary) encBool := by logspace
    exact (ComputableInLogSpace.bitsAny id).comp' (hlen.mapToBits_range hrow)
  exact hbase.comp' hf

@[local fun_prop]
private theorem computableInLogSpace_impEdgeAt {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} {u w : α → ℕ}
    (hf : ComputableInLogSpace f encIn encCNF)
    (hu : ComputableInLogSpace u encIn encUnary) (hw : ComputableInLogSpace w encIn encUnary) :
    ComputableInLogSpace (fun a => impEdgeAt (f a) (u a) (w a)) encIn encBool := by
  have hbase : ComputableInLogSpace (fun x : (CNF ℕ × ℕ) × ℕ => impEdgeAt x.1.1 x.1.2 x.2)
      (encProd (encProd encCNF encUnary) encUnary) encBool := by
    have hf₀ : ComputableInLogSpace (fun x : (CNF ℕ × ℕ) × ℕ => x.1.1)
        (encProd (encProd encCNF encUnary) encUnary) encCNF :=
      (ComputableInLogSpace.fst encCNF encUnary).comp' (ComputableInLogSpace.fst _ encUnary)
    have hlen := computableInLogSpace_cnfLength hf₀
    have hf₁ : ComputableInLogSpace (fun y : ((CNF ℕ × ℕ) × ℕ) × ℕ => y.1.1.1)
        (encProd (encProd (encProd encCNF encUnary) encUnary) encUnary) encCNF :=
      hf₀.comp' (ComputableInLogSpace.fst _ encUnary)
    have hu₁ : ComputableInLogSpace (fun y : ((CNF ℕ × ℕ) × ℕ) × ℕ => y.1.1.2)
        (encProd (encProd (encProd encCNF encUnary) encUnary) encUnary) encUnary :=
      (ComputableInLogSpace.snd encCNF encUnary).comp'
        ((ComputableInLogSpace.fst _ encUnary).comp' (ComputableInLogSpace.fst _ encUnary))
    have hw₁ : ComputableInLogSpace (fun y : ((CNF ℕ × ℕ) × ℕ) × ℕ => y.1.2)
        (encProd (encProd (encProd encCNF encUnary) encUnary) encUnary) encUnary :=
      (ComputableInLogSpace.snd _ encUnary).comp' (ComputableInLogSpace.fst _ encUnary)
    have hk₁ : ComputableInLogSpace (fun y : ((CNF ℕ × ℕ) × ℕ) × ℕ => y.2)
        (encProd (encProd (encProd encCNF encUnary) encUnary) encUnary) encUnary :=
      ComputableInLogSpace.snd _ encUnary
    have hcb := computableInLogSpace_clauseImplies
      (computableInLogSpace_clauseAt hf₁ hk₁)
      (computableInLogSpace_litOf hf₁ hu₁) (computableInLogSpace_litOf hf₁ hw₁)
    exact ((ComputableInLogSpace.bitsAny id).comp' (hlen.mapToBits_range hcb)).congr_fun
      fun _ => rfl
  have hargs : ComputableInLogSpace (fun a => ((f a, u a), w a)) encIn
      (encProd (encProd encCNF encUnary) encUnary) := by logspace
  exact (hbase.comp' hargs).congr_fun fun _ => rfl

@[local fun_prop]
private theorem computableInLogSpace_twoLayerMatrix {α : Type} {encIn : α ↪ List Bool}
    {f : α → CNF ℕ} {i : α → ℕ}
    (hf : ComputableInLogSpace f encIn encCNF) (hi : ComputableInLogSpace i encIn encUnary) :
    ComputableInLogSpace (fun a => twoLayerMatrix (f a) (i a)) encIn encBits := by
  have hbase : ComputableInLogSpace (fun x : CNF ℕ × ℕ => twoLayerMatrix x.1 x.2)
      (encProd encCNF encUnary) encBits := by
    have hN : ComputableInLogSpace (fun x : CNF ℕ × ℕ => 4 * x.1.flatten.length)
        (encProd encCNF encUnary) encUnary := by logspace
    have hφ : ComputableInLogSpace (fun y : (CNF ℕ × ℕ) × ℕ => y.1.1)
        (encProd (encProd encCNF encUnary) encUnary) encCNF :=
      (ComputableInLogSpace.fst encCNF encUnary).comp' (ComputableInLogSpace.fst _ encUnary)
    have hi₁ : ComputableInLogSpace (fun y : (CNF ℕ × ℕ) × ℕ => y.1.2)
        (encProd (encProd encCNF encUnary) encUnary) encUnary :=
      (ComputableInLogSpace.snd encCNF encUnary).comp' (ComputableInLogSpace.fst _ encUnary)
    have hp₁ : ComputableInLogSpace (fun y : (CNF ℕ × ℕ) × ℕ => y.2)
        (encProd (encProd encCNF encUnary) encUnary) encUnary :=
      ComputableInLogSpace.snd _ encUnary
    have hflatLen := computableInLogSpace_clauseLength (computableInLogSpace_flatten hφ)
    have hV := (ComputableInLogSpace.const 2).unaryMul hflatLen
    have hN₁ := (ComputableInLogSpace.const 4).unaryMul hflatLen
    have hu := hp₁.unaryDiv hN₁
    have hw := hp₁.unaryMod hN₁
    have hcell : ComputableInLogSpace (fun y : (CNF ℕ × ℕ) × ℕ =>
        twoLayerEdge y.1.1 y.1.2
          (y.2 / (4 * y.1.1.flatten.length)) (y.2 % (4 * y.1.1.flatten.length)))
        (encProd (encProd encCNF encUnary) encUnary) encBool :=
      ((((hu.unaryDiv hV).unaryEq (hw.unaryDiv hV)).bool_and
        (computableInLogSpace_impEdgeAt hφ (hu.unaryMod hV) (hw.unaryMod hV))).bool_or
        ((hu.unaryEq ((ComputableInLogSpace.const 2).unaryMul hi₁)).bool_and
          (hw.unaryEq (hV.unaryAdd ((ComputableInLogSpace.const 2).unaryMul hi₁))))).congr_fun
        fun _ => rfl
    exact ((hN.unaryMul hN).mapToBits_range hcell).congr_fun fun _ => rfl
  have hargs : ComputableInLogSpace (fun a => (f a, i a)) encIn (encProd encCNF encUnary) := by
    logspace
  exact (hbase.comp' hargs).congr_fun fun _ => rfl

private theorem computableInLogSpace_query :
    ComputableInLogSpace (fun x : CNF ℕ × ℕ => query x.1 x.2)
      (encProd encCNF encUnary) encSTCON := by
  have hword : ComputableInLogSpace (fun x : CNF ℕ × ℕ =>
      if x.2 = 0 then if hasBadClause x.1 then yesSTCON.encode else noSTCON.encode
      else if x.2 - 1 < x.1.flatten.length then
        List.replicate (4 * x.1.flatten.length) true ++ ([false] ++
          (List.replicate (2 * (x.2 - 1) + 1) true ++ ([false] ++
            (List.replicate (2 * x.1.flatten.length + (2 * (x.2 - 1) + 1)) true ++ ([false] ++
              twoLayerMatrix x.1 (x.2 - 1))))))
      else noSTCON.encode) (encProd encCNF encUnary) encBits := by logspace
  refine hword.congr fun ⟨φ, k⟩ => ?_
  by_cases hk0 : k = 0
  · by_cases hb : hasBadClause φ = true <;>
      simp only [query, hk0, hb, ↓reduceIte, encSTCON_apply, encBits_apply, Bool.false_eq_true]
  · by_cases hlt : k - 1 < φ.flatten.length
    · simp only [query, hk0, hlt, ↓reduceIte, ↓reduceDIte, encSTCON_apply, STCONInstance.encode,
        encBits_apply, List.singleton_append]
      rw [contradictionSTCON_matrix_eq]
      rfl
    · simp only [query, hk0, hlt, ↓reduceIte, ↓reduceDIte, encSTCON_apply, encBits_apply]

private theorem logSpaceDTTReducible_STCON :
    LogSpaceDTTReducible encCNF encSTCON TwoSATᶜ STCON := by
  refine ⟨fun φ => 1 + φ.flatten.length, fun x => query x.1 x.2,
    ⟨by logspace, computableInLogSpace_query⟩, fun φ => ?_⟩
  simp only [Set.mem_compl_iff, notMem_TwoSAT_iff]
  constructor
  · intro h
    by_cases hbad : hasBadClause φ = true
    · exact ⟨0, by omega, by simp [query, hbad, yesSTCON_mem]⟩
    · have hnotbad : ¬((∃ c ∈ φ, 2 < c.length) ∨ [] ∈ φ) :=
        fun h' => hbad ((hasBadClause_eq_true_iff φ).mpr h')
      obtain ⟨v, h₁, h₂⟩ :=
        (h.resolve_left fun h' => hnotbad (.inl h')).resolve_left fun h' => hnotbad (.inr h')
      have hw : ∀ c ∈ φ, c.length ≤ 2 := fun c hc =>
        Nat.le_of_not_lt fun h' => hnotbad (Or.inl ⟨c, hc, h'⟩)
      rcases Relation.ReflTransGen.cases_head h₁ with heq | ⟨_, ⟨c, hc, hneg, -, -⟩, _⟩
      · exact absurd heq (by simp)
      · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp (List.mem_flatten.mpr ⟨c, hc, hneg⟩)
        have hv : φ.flatten[i].1 = v := congrArg Prod.fst hi_eq
        refine ⟨i + 1, by omega, ?_⟩
        simp only [query, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, hi, ↓reduceDIte]
        exact contradictionSTCON_complete hw hi (hv.symm ▸ h₁) (hv.symm ▸ h₂)
  · rintro ⟨k, hk, hq⟩
    by_cases hk0 : k = 0
    · simp only [query, hk0, ↓reduceIte] at hq
      by_cases hb : hasBadClause φ = true
      · exact ((hasBadClause_eq_true_iff φ).mp hb).imp id Or.inl
      · simp [hb, noSTCON_notMem] at hq
    · have hlt : k - 1 < φ.flatten.length := by omega
      simp only [query, hk0, ↓reduceIte, hlt, ↓reduceDIte] at hq
      exact Or.inr (Or.inr ⟨φ.flatten[k - 1].1, contradictionSTCON_sound hlt hq⟩)

end TwoSAT

/-- **The complement of `TwoSAT` is decided in nondeterministic logarithmic space**: one
nondeterministic machine decides it within space logarithmic in the length of the encoding,
every branch halting. -/
theorem TwoSAT.exists_decidesInLogSpace_compl :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : _root_.Turing.MultiTapeNTM k Bool State)
      (c : ℕ), ntm.DecidesInSpace encCNF TwoSATᶜ fun φ =>
        c * (Nat.log2 (encCNF φ).length + 1) :=
  TwoSAT.logSpaceDTTReducible_STCON.mem_NL STCON.mem_NL

end Cslib.Complexity
