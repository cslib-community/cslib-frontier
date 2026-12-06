/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Three-Dimensional Matching

An instance of *3-Dimensional Matching* (`ThreeDM`; [Karp1972], [GareyJohnson1979]) consists of a
common cardinality `size` for three disjoint sets `W`, `X`, `Y` (represented by
`{0, ..., size - 1}`) and a list of candidate triples `triples` in `W × X × Y`
(`Cslib.Complexity.ThreeDMTriple`). It is a yes-instance when every candidate triple lies in
`{0, ..., size - 1}³` and some sublist `M` of `triples` covers every element of `W`, `X`, and `Y`
exactly once (`Cslib.Complexity.IsThreeDM`).

Instances are encoded in unary (`Cslib.Complexity.encThreeDM`) so that `ThreeDM` is NP-complete even
with unary coordinates, which makes subsequent reductions to strongly NP-complete numerical problems
direct.

Membership in NP (`Cslib.Complexity.ThreeDM_mem_NP`) selects a subset of `triples` via a mask
witness and verifies that each coordinate in `{0, ..., size - 1}` occurs exactly once. NP-hardness
(`Cslib.Complexity.ThreeDM_npHard`) reduces from positive exact-three exact-one satisfiability with
at most three occurrences per variable (`Cslib.Complexity.PositiveOneInExactThreeSATThree`) using
cyclic variable gadgets and garbage collection slots in the third coordinate.

## Main definitions

* `Cslib.Complexity.ThreeDMTriple`: a candidate triple `(w, x, y)` in `W × X × Y`.
* `Cslib.Complexity.encThreeDMTriple`: unary encoding of `ThreeDMTriple`.
* `Cslib.Complexity.ThreeDMInstance`: an instance `(size, triples)` of 3-Dimensional Matching.
* `Cslib.Complexity.encThreeDM`: unary encoding of `ThreeDMInstance`.
* `Cslib.Complexity.IsThreeDM`: predicate for a valid 3-dimensional matching.
* `Cslib.Complexity.ThreeDM`: the 3-Dimensional Matching decision problem.
* `Cslib.Complexity.ThreeDM.reduce`: polynomial-time reduction from
  `PositiveOneInExactThreeSATThree` to `ThreeDM`.

## Main results

* `Cslib.Complexity.IsThreeDM.length_eq`, `Cslib.Complexity.IsThreeDM.nodup`,
  `Cslib.Complexity.IsThreeDM.lt_size`, `Cslib.Complexity.isThreeDM_iff_nodup`: structural
  properties and duplicate-free characterization of 3-dimensional matchings.
* `Cslib.Complexity.ThreeDM_mem_NP`: `ThreeDM` belongs to NP under `encThreeDM`.
* `Cslib.Complexity.ThreeDM.computableInPolyTime_reduce`: the reduction is polynomial-time.
* `Cslib.Complexity.ThreeDM.reduce_mem_iff`: correctness of the reduction.
* `Cslib.Complexity.polyTimeReducible_PositiveOneInExactThreeSATThree_ThreeDM`:
  polynomial-time reducibility from `PositiveOneInExactThreeSATThree` to `ThreeDM`.
* `Cslib.Complexity.ThreeDM_npHard`, `Cslib.Complexity.ThreeDM_npComplete`:
  `ThreeDM` is NP-complete under unary encoding ([Karp1972], [GareyJohnson1979]).

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*][GareyJohnson1979]
* [R. M. Karp, *Reducibility Among Combinatorial Problems*][Karp1972]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- A candidate triple `(w, x, y)` in `W × X × Y` for 3-Dimensional Matching. -/
@[ext]
structure ThreeDMTriple where
  /-- First coordinate in `W`. -/
  w : ℕ
  /-- Second coordinate in `X`. -/
  x : ℕ
  /-- Third coordinate in `Y`. -/
  y : ℕ
  deriving DecidableEq, Repr

/-- Unary encoding of a `ThreeDMTriple`: the three coordinates `(w, x, y)` in unary. -/
enc_structure encThreeDMTriple : ThreeDMTriple where
  w : encUnary,
  x : encUnary,
  y : encUnary

/-- An instance of 3-Dimensional Matching: a common cardinality `size` of three disjoint sets
`W`, `X`, `Y` (represented by `{0, ..., size - 1}`) and a list of candidate triples. -/
@[ext]
structure ThreeDMInstance where
  /-- The common size `q` of the three coordinate sets `{0, ..., q - 1}`. -/
  size : ℕ
  /-- The list of candidate triples `(w, x, y)`. -/
  triples : List ThreeDMTriple
  deriving DecidableEq, Repr

/-- Unary encoding of a `ThreeDMInstance`: the size in unary paired with the framed list of
unary coordinate triples. -/
enc_structure encThreeDM : ThreeDMInstance where
  size : encUnary,
  triples : (encList encThreeDMTriple)

end Cslib.Complexity

end

public section

namespace Cslib.Complexity

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- A list `M` of triples is a 3-dimensional matching for `inst` if every triple of `M` belongs
to `inst.triples` and each of the three coordinate projections of `M` is a permutation of
`List.range inst.size`. -/
structure IsThreeDM (inst : ThreeDMInstance) (M : List ThreeDMTriple) : Prop where
  /-- Every triple of `M` belongs to the instance's candidate list. -/
  subset_triples : ∀ t ∈ M, t ∈ inst.triples
  /-- The first-coordinate projection of `M` permutes `List.range inst.size`. -/
  perm_w : (M.map ThreeDMTriple.w).Perm (List.range inst.size)
  /-- The second-coordinate projection of `M` permutes `List.range inst.size`. -/
  perm_x : (M.map ThreeDMTriple.x).Perm (List.range inst.size)
  /-- The third-coordinate projection of `M` permutes `List.range inst.size`. -/
  perm_y : (M.map ThreeDMTriple.y).Perm (List.range inst.size)

/-- A 3-dimensional matching has length equal to `inst.size`. -/
theorem IsThreeDM.length_eq {inst : ThreeDMInstance} {M : List ThreeDMTriple}
    (h : IsThreeDM inst M) : M.length = inst.size := by
  simpa only [List.length_map, List.length_range] using h.perm_w.length_eq

/-- A 3-dimensional matching is duplicate-free. -/
theorem IsThreeDM.nodup {inst : ThreeDMInstance} {M : List ThreeDMTriple}
    (h : IsThreeDM inst M) : M.Nodup :=
  List.Nodup.of_map _ (h.perm_w.nodup_iff.mpr List.nodup_range)

/-- Every coordinate of a triple in a 3-dimensional matching is strictly less than `inst.size`. -/
theorem IsThreeDM.lt_size {inst : ThreeDMInstance} {M : List ThreeDMTriple}
    (h : IsThreeDM inst M) {t : ThreeDMTriple} (ht : t ∈ M) :
    t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size :=
  ⟨List.mem_range.mp (h.perm_w.subset (List.mem_map.mpr ⟨t, ht, rfl⟩)),
    List.mem_range.mp (h.perm_x.subset (List.mem_map.mpr ⟨t, ht, rfl⟩)),
    List.mem_range.mp (h.perm_y.subset (List.mem_map.mpr ⟨t, ht, rfl⟩))⟩

private theorem count_range_eq (n u : ℕ) :
    (List.range n).count u = if u < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.count_append, ih]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega

private theorem perm_range_iff_nodup_length_lt {l : List ℕ} {q : ℕ} :
    l.Perm (List.range q) ↔ l.Nodup ∧ l.length = q ∧ ∀ x ∈ l, x < q := by
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr List.nodup_range,
      h.length_eq.trans List.length_range,
      fun x hx => List.mem_range.mp (h.subset hx)⟩
  · rintro ⟨hnd, hlen, hlt⟩
    have hsub : l.toFinset ⊆ Finset.range q :=
      fun x hx => Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    have hcard : (Finset.range q).card ≤ l.toFinset.card := by
      rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun x => ?_
    rw [← List.mem_toFinset, heq, Finset.mem_range, List.mem_range]

private theorem perm_range_iff_count {l : List ℕ} {q : ℕ} :
    l.Perm (List.range q) ↔ (∀ x ∈ l, x < q) ∧ ∀ u < q, l.count u = 1 := by
  constructor
  · intro h
    refine ⟨fun x hx => List.mem_range.mp (h.subset hx), fun u hu => ?_⟩
    rw [List.perm_iff_count.mp h u, count_range_eq]
    simp [hu]
  · rintro ⟨hlt, hcnt⟩
    refine List.perm_iff_count.mpr fun u => ?_
    rw [count_range_eq]
    split_ifs with hu
    · exact hcnt u hu
    · exact List.count_eq_zero.mpr fun hm => hu (hlt u hm)

/-- Characterization of `IsThreeDM` in terms of duplicate-freeness, length, and coordinate
bounds. -/
theorem isThreeDM_iff_nodup {inst : ThreeDMInstance} {M : List ThreeDMTriple} :
    IsThreeDM inst M ↔
      M.Nodup ∧
      (∀ t ∈ M, t ∈ inst.triples) ∧
      M.length = inst.size ∧
      (M.map ThreeDMTriple.w).Nodup ∧
      (M.map ThreeDMTriple.x).Nodup ∧
      (M.map ThreeDMTriple.y).Nodup ∧
      ∀ t ∈ M, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size := by
  constructor
  · intro h
    exact ⟨h.nodup, h.subset_triples, h.length_eq,
      (perm_range_iff_nodup_length_lt.mp h.perm_w).1,
      (perm_range_iff_nodup_length_lt.mp h.perm_x).1,
      (perm_range_iff_nodup_length_lt.mp h.perm_y).1,
      fun t ht => h.lt_size ht⟩
  · rintro ⟨_, hsub, hlen, hndw, hndx, hndy, hlt⟩
    refine ⟨hsub,
      perm_range_iff_nodup_length_lt.mpr ⟨hndw, by simpa only [List.length_map] using hlen,
        fun u hu => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
          exact (hlt t ht).1⟩,
      perm_range_iff_nodup_length_lt.mpr ⟨hndx, by simpa only [List.length_map] using hlen,
        fun u hu => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
          exact (hlt t ht).2.1⟩,
      perm_range_iff_nodup_length_lt.mpr ⟨hndy, by simpa only [List.length_map] using hlen,
        fun u hu => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
          exact (hlt t ht).2.2⟩⟩

/-- **3-Dimensional Matching (3DM)**: instances whose candidate triples all lie in
`{0, ..., size - 1}³` and have a 3-dimensional matching. -/
@[expose] def ThreeDM : Set ThreeDMInstance :=
  {inst | (∀ t ∈ inst.triples, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) ∧
    ∃ M, IsThreeDM inst M}

namespace ThreeDM

/-! ### Membership in NP -/

private def check (x : ThreeDMInstance × List ThreeDMTriple) : Bool :=
  (x.1.triples.all fun t =>
    decide (t.w < x.1.size) && decide (t.x < x.1.size) && decide (t.y < x.1.size)) &&
  (List.range x.1.size).all (fun u => decide (x.2.countP (fun t => t.w == u) = 1)) &&
  (List.range x.1.size).all (fun u => decide (x.2.countP (fun t => t.x == u) = 1)) &&
  (List.range x.1.size).all (fun u => decide (x.2.countP (fun t => t.y == u) = 1))

private theorem countP_eq_card_filter_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℕ) (u : ℕ) :
    l.countP (fun t => f t == u) = (l.toFinset.filter fun t => f t = u).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hl.filter fun t => f t == u), List.toFinset_filter]
  simp

private theorem count_map_eq_card_filter_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℕ) (u : ℕ) :
    (l.map f).count u = (l.toFinset.filter fun t => f t = u).card := by
  have hlen : (l.map f).count u = (l.filter fun t => decide (f t = u)).length := by
    clear hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.count_cons, List.filter_cons, ih]
      simp only [beq_iff_eq]
      by_cases h : f a = u <;> simp [h]
  rw [hlen, ← List.toFinset_card_of_nodup (hl.filter fun t => decide (f t = u)),
    List.toFinset_filter]
  simp

private theorem check_iff (inst : ThreeDMInstance) (l : List ThreeDMTriple) (hl : l.Nodup) :
    check (inst, l) = true ↔
      (∀ t ∈ inst.triples, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) ∧
      (∀ u < inst.size, (l.toFinset.filter fun t => t.w = u).card = 1) ∧
      (∀ u < inst.size, (l.toFinset.filter fun t => t.x = u).card = 1) ∧
      (∀ u < inst.size, (l.toFinset.filter fun t => t.y = u).card = 1) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    countP_eq_card_filter_toFinset hl, and_assoc]

private theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encThreeDM (encList encThreeDMTriple)) encBool := by
  polytime [check]

/-! ### Reduction from `PositiveOneInExactThreeSATThree` -/

private def occVar (φ : CNF ℕ) (o : ℕ) : ℕ :=
  ((φ.getD (o / 3) []).getD (o % 3) (0, false)).1

private def varOccs (φ : CNF ℕ) (v : ℕ) : List ℕ :=
  (List.range (3 * φ.length)).filter fun o => occVar φ o == v

private def trueTriples (O : List ℕ) : List ThreeDMTriple :=
  O.map fun o => ⟨o, o, o / 3⟩

private def falseTriples (m : ℕ) (O : List ℕ) : List ThreeDMTriple :=
  (List.range O.length).flatMap fun j =>
    (List.range (2 * m)).map fun g =>
      ⟨O.getD j 0, O.getD ((j + 1) % O.length) 0, m + g⟩

private def varGadget (φ : CNF ℕ) (v : ℕ) : List ThreeDMTriple :=
  trueTriples (varOccs φ v) ++ falseTriples φ.length (varOccs φ v)

private def noInstance : ThreeDMInstance := ⟨1, []⟩

/-- The polynomial-time reduction from `PositiveOneInExactThreeSATThree` to `ThreeDM`. -/
def reduce (φ : CNF ℕ) : ThreeDMInstance :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    ⟨3 * φ.length, φ.distinctVars.flatMap (varGadget φ)⟩
  else noInstance

@[fun_prop]
private theorem computableInPolyTime_occVar {β : Type} {encIn : β ↪ List Bool}
    {fφ : β → CNF ℕ} {fo : β → ℕ}
    (hφ : ComputableInPolyTime fφ encIn encCNF) (ho : ComputableInPolyTime fo encIn encUnary) :
    ComputableInPolyTime (fun b => occVar (fφ b) (fo b)) encIn encNat := by
  polytime [occVar]

@[fun_prop]
private theorem computableInPolyTime_varOccs {β : Type} {encIn : β ↪ List Bool}
    {fφ : β → CNF ℕ} {fv : β → ℕ}
    (hφ : ComputableInPolyTime fφ encIn encCNF) (hv : ComputableInPolyTime fv encIn encNat) :
    ComputableInPolyTime (fun b => varOccs (fφ b) (fv b)) encIn (encList encUnary) := by
  polytime [varOccs]

@[fun_prop]
private theorem computableInPolyTime_trueTriples {β : Type} {encIn : β ↪ List Bool}
    {fO : β → List ℕ} (hO : ComputableInPolyTime fO encIn (encList encUnary)) :
    ComputableInPolyTime (fun b => trueTriples (fO b)) encIn (encList encThreeDMTriple) := by
  polytime [trueTriples]

@[fun_prop]
private theorem computableInPolyTime_falseTriples {β : Type} {encIn : β ↪ List Bool}
    {fm : β → ℕ} {fO : β → List ℕ}
    (hm : ComputableInPolyTime fm encIn encUnary)
    (hO : ComputableInPolyTime fO encIn (encList encUnary)) :
    ComputableInPolyTime (fun b => falseTriples (fm b) (fO b)) encIn
      (encList encThreeDMTriple) := by
  polytime [falseTriples]

@[fun_prop]
private theorem computableInPolyTime_varGadget {β : Type} {encIn : β ↪ List Bool}
    {fφ : β → CNF ℕ} {fv : β → ℕ}
    (hφ : ComputableInPolyTime fφ encIn encCNF) (hv : ComputableInPolyTime fv encIn encNat) :
    ComputableInPolyTime (fun b => varGadget (fφ b) (fv b)) encIn (encList encThreeDMTriple) := by
  polytime [varGadget]

/-- The reduction from `PositiveOneInExactThreeSATThree` to `ThreeDM` is computable in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_reduce : ComputableInPolyTime reduce encCNF encThreeDM := by
  polytime [reduce]

/-! ### Structural properties of the reduction -/

private theorem mem_varOccs {φ : CNF ℕ} {v o : ℕ} :
    o ∈ varOccs φ v ↔ o < 3 * φ.length ∧ occVar φ o = v := by
  simp [varOccs]

private theorem nodup_varOccs (φ : CNF ℕ) (v : ℕ) : (varOccs φ v).Nodup :=
  List.nodup_range.filter _

private theorem occVar_eq {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    {o i p : ℕ} (hi : i < φ.length) (hp : p < 3) (ho : o = 3 * i + p) :
    occVar φ o = (φ[i][p]'(by rw [(hcl _ (List.getElem_mem hi)).1]; exact hp)).1 := by
  subst ho
  have hdiv : (3 * i + p) / 3 = i := by omega
  have hmod : (3 * i + p) % 3 = p := by omega
  have hp' : p < φ[i].length := by
    rw [(hcl _ (List.getElem_mem hi)).1]
    exact hp
  simp only [occVar, hdiv, hmod, List.getD_eq_getElem φ [] hi]
  rw [List.getD_eq_getElem (φ[i]) (0, false) hp']

private theorem mem_distinctVars_of_occVar {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup) {o : ℕ} (ho : o < 3 * φ.length) :
    occVar φ o ∈ φ.distinctVars := by
  have hi : o / 3 < φ.length := by omega
  have hp : o % 3 < 3 := by omega
  have hlen : φ[o / 3].length = 3 := (hcl _ (List.getElem_mem hi)).1
  rw [occVar_eq hcl hi hp (by omega), CNF.mem_distinctVars]
  exact CNF.mem_vars.mpr
    ⟨φ[o / 3], List.getElem_mem hi, (φ[o / 3][o % 3]'(by omega)).2, List.getElem_mem (by omega)⟩

private theorem one_le_length_varOccs {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup) {v : ℕ} (hv : v ∈ φ.distinctVars) :
    1 ≤ (varOccs φ v).length := by
  rw [CNF.mem_distinctVars] at hv
  obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.mp hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨p, hp, hlp⟩ := List.getElem_of_mem hlb
  have hcl3 : φ[i].length = 3 := (hcl _ (List.getElem_mem hi)).1
  have ho : 3 * i + p < 3 * φ.length := by omega
  have hocc : occVar φ (3 * i + p) = v := by
    rw [occVar_eq hcl hi (by omega) rfl, hlp]
  exact List.length_pos_of_mem (mem_varOccs.mpr ⟨ho, hocc⟩)

private theorem perm_flatten_varOccs {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup) :
    ((φ.distinctVars.map (varOccs φ)).flatten).Perm (List.range (3 * φ.length)) := by
  have hnd : ((φ.distinctVars.map (varOccs φ)).flatten).Nodup := by
    refine List.nodup_flatten.mpr ⟨by simp [nodup_varOccs], ?_⟩
    refine List.pairwise_map.mpr ((CNF.nodup_distinctVars φ).imp_of_mem fun {v w} _ _ hvw => ?_)
    refine List.disjoint_left.mpr fun o hvo hwo => hvw ?_
    exact (mem_varOccs.mp hvo).2.symm.trans (mem_varOccs.mp hwo).2
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun o => ?_
  rw [List.mem_flatten, List.mem_range]
  constructor
  · rintro ⟨O, hO, ho⟩
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hO
    exact (mem_varOccs.mp ho).1
  · intro ho
    exact ⟨varOccs φ (occVar φ o),
      List.mem_map.mpr ⟨occVar φ o, mem_distinctVars_of_occVar hcl ho, rfl⟩,
      mem_varOccs.mpr ⟨ho, rfl⟩⟩

private theorem mem_trueTriples {O : List ℕ} {t : ThreeDMTriple} :
    t ∈ trueTriples O ↔ ∃ o ∈ O, t = ⟨o, o, o / 3⟩ := by
  simp only [trueTriples, List.mem_map, eq_comm]

private theorem mem_falseTriples {m : ℕ} {O : List ℕ} {t : ThreeDMTriple} :
    t ∈ falseTriples m O ↔
      ∃ j < O.length, ∃ g < 2 * m,
        t = ⟨O.getD j 0, O.getD ((j + 1) % O.length) 0, m + g⟩ := by
  simp only [falseTriples, List.mem_flatMap, List.mem_map, List.mem_range, eq_comm]

private theorem reduce_of_syntaxCheck {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) :
    reduce φ = ⟨3 * φ.length, φ.distinctVars.flatMap (varGadget φ)⟩ := by
  simp [reduce, hs]

private theorem lt_size_of_mem_reduce {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {t : ThreeDMTriple} (ht : t ∈ (reduce φ).triples) :
    t.w < 3 * φ.length ∧ t.x < 3 * φ.length ∧ t.y < 3 * φ.length := by
  obtain ⟨hcl, -, -⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  rw [reduce_of_syntaxCheck hs] at ht
  obtain ⟨v, hv, htv⟩ := List.mem_flatMap.mp ht
  have hd : 1 ≤ (varOccs φ v).length := one_le_length_varOccs hcl hv
  rcases List.mem_append.mp htv with htr | hfl
  · obtain ⟨o, ho, rfl⟩ := mem_trueTriples.mp htr
    have hlt := (mem_varOccs.mp ho).1
    exact ⟨hlt, hlt, by dsimp only; omega⟩
  · obtain ⟨j, hj, g, hg, rfl⟩ := mem_falseTriples.mp hfl
    have hnext : (j + 1) % (varOccs φ v).length < (varOccs φ v).length :=
      Nat.mod_lt _ (by omega)
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hnext]
    exact ⟨(mem_varOccs.mp (List.getElem_mem hj)).1,
      (mem_varOccs.mp (List.getElem_mem hnext)).1, by dsimp only; omega⟩

/-! ### Correctness of the reduction -/

private theorem countP_eval_eq {σ : ℕ → Bool} {c : Clause ℕ} (hpos : ∀ l ∈ c, l.2 = true) :
    c.countP (Literal.eval σ) = (c.map Prod.fst).countP σ := by
  rw [List.countP_map]
  refine List.countP_congr fun l hl => ?_
  simp [Literal.eval, hpos l hl]

private theorem existsUnique_of_countP_eq_one {α : Type*} {l : List α} {p : α → Bool}
    (h : l.countP p = 1) : ∃ a ∈ l, p a = true ∧ ∀ b ∈ l, p b = true → b = a := by
  rw [List.countP_eq_length_filter] at h
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
  have hmem : ∀ x, x ∈ l ∧ p x = true ↔ x = a := fun x => by
    rw [← List.mem_filter, ha, List.mem_singleton]
  exact ⟨a, ((hmem a).mpr rfl).1, ((hmem a).mpr rfl).2, fun b hb hpb => (hmem b).mp ⟨hb, hpb⟩⟩

private theorem countP_eq_one_of_unique {l : List ℕ} {p : ℕ → Bool} {a : ℕ} (hl : l.Nodup)
    (ha : a ∈ l) (hpa : p a = true) (huniq : ∀ b ∈ l, p b = true → b = a) : l.countP p = 1 := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter p)]
  refine Finset.card_eq_one.mpr ⟨a, Finset.ext fun b => ?_⟩
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨hb, hpb⟩ => huniq b hb hpb, fun h => h ▸ ⟨ha, hpa⟩⟩

private theorem mem_varGadget_of_w_mem {φ : CNF ℕ} {t : ThreeDMTriple} {v : ℕ}
    (ht : t ∈ φ.distinctVars.flatMap (varGadget φ)) (htO : t.w ∈ varOccs φ v) :
    t ∈ varGadget φ v := by
  obtain ⟨w, _, htw⟩ := List.mem_flatMap.mp ht
  have htw1 : t.w ∈ varOccs φ w := by
    rcases List.mem_append.mp htw with htr | hfl
    · obtain ⟨o, ho, rfl⟩ := mem_trueTriples.mp htr
      exact ho
    · obtain ⟨k, hk, _, _, rfl⟩ := mem_falseTriples.mp hfl
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
  have hwv : w = v := (mem_varOccs.mp htw1).2.symm.trans (mem_varOccs.mp htO).2
  exact hwv ▸ htw

private theorem mem_trueTriples_of_y_lt {φ : CNF ℕ} {v : ℕ} {t : ThreeDMTriple}
    (htg : t ∈ varGadget φ v) (hlt : t.y < φ.length) : t ∈ trueTriples (varOccs φ v) := by
  rcases List.mem_append.mp htg with htr | hfl
  · exact htr
  · obtain ⟨_, _, g, _, rfl⟩ := mem_falseTriples.mp hfl
    dsimp only at hlt
    omega

private theorem subset_varGadget_of_isThreeDM {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {M : List ThreeDMTriple} (hM : IsThreeDM (reduce φ) M) {t : ThreeDMTriple} (ht : t ∈ M) :
    t ∈ φ.distinctVars.flatMap (varGadget φ) := by
  have := hM.subset_triples t ht
  rwa [reduce_of_syntaxCheck hs] at this

private theorem exists_occ_of_mem_clause_vars {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    {i v : ℕ} (hi : i < φ.length) (hv : v ∈ φ[i].map Prod.fst) :
    ∃ p, ∃ hp : p < 3, 3 * i + p < 3 * φ.length ∧ occVar φ (3 * i + p) = v ∧
      (φ[i][p]'(by rw [(hcl _ (List.getElem_mem hi)).1]; exact hp)).1 = v := by
  have hcl3 : φ[i].length = 3 := (hcl _ (List.getElem_mem hi)).1
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl
  exact ⟨p, by omega, by omega, occVar_eq hcl hi (by omega) rfl, rfl⟩

private theorem false_of_prev_false {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {M : List ThreeDMTriple} (hM : IsThreeDM (reduce φ) M) {v : ℕ}
    {j : ℕ} (hj : j < (varOccs φ v).length)
    (hex : ∃ t ∈ M, t.w = (varOccs φ v)[j] ∧ φ.length ≤ t.y)
    {t' : ThreeDMTriple} (ht'M : t' ∈ M)
    (ht'w : t'.w = (varOccs φ v)[(j + 1) % (varOccs φ v).length]'(Nat.mod_lt _ (by omega))) :
    φ.length ≤ t'.y := by
  set O := varOccs φ v
  set d := O.length
  have hMnd2 : (M.map ThreeDMTriple.x).Nodup :=
    (perm_range_iff_nodup_length_lt.mp hM.perm_x).1
  obtain ⟨t, htM, htw, hty⟩ := hex
  have htv : t ∈ varGadget φ v :=
    mem_varGadget_of_w_mem (subset_varGadget_of_isThreeDM hs hM htM) (htw ▸ List.getElem_mem hj)
  have htfalse : t ∈ falseTriples φ.length O := by
    rcases List.mem_append.mp htv with htr | hfl
    · obtain ⟨o, ho, rfl⟩ := mem_trueTriples.mp htr
      have := (mem_varOccs.mp ho).1
      dsimp only at hty
      omega
    · exact hfl
  obtain ⟨j₀, hj₀, g, _, ht_eq⟩ := mem_falseTriples.mp htfalse
  have hj₀j : j₀ = j := by
    have hget : O[j₀] = O[j] := by
      rw [← List.getD_eq_getElem O 0 hj₀]
      have : t.w = O.getD j₀ 0 := by rw [ht_eq]
      exact this.symm.trans htw
    exact (List.Nodup.getElem_inj_iff (nodup_varOccs φ v)).mp hget
  have htx : t.x = O[(j + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) := by
    have h1 : t.x = O.getD ((j₀ + 1) % d) 0 := congrArg ThreeDMTriple.x ht_eq
    rw [hj₀j] at h1
    exact h1.trans (List.getD_eq_getElem O 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hj)))
  by_contra hlt
  push Not at hlt
  have ht'v : t' ∈ varGadget φ v :=
    mem_varGadget_of_w_mem (subset_varGadget_of_isThreeDM hs hM ht'M)
      (ht'w ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))
  obtain ⟨o', _, ht'_eq⟩ := mem_trueTriples.mp (mem_trueTriples_of_y_lt ht'v hlt)
  have ht'x : t'.x = t'.w := by rw [ht'_eq]
  have heq : t = t' := List.inj_on_of_nodup_map hMnd2 htM ht'M (by rw [htx, ht'x, ht'w])
  rw [heq] at hty
  omega

/-- In any 3-dimensional matching of `reduce φ`, the occurrences of a variable `v` are either all
matched by TRUE triples (`t.y < φ.length`) or all matched by FALSE triples (`φ.length ≤ t.y`). -/
private theorem all_false_of_exists_false {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {M : List ThreeDMTriple} (hM : IsThreeDM (reduce φ) M)
    {v : ℕ} (hv : v ∈ φ.distinctVars) :
    ∀ (j : ℕ) (hj : j < (varOccs φ v).length),
      (∃ t ∈ M, t.w = (varOccs φ v)[j] ∧ φ.length ≤ t.y) →
      ∀ (j' : ℕ) (hj' : j' < (varOccs φ v).length) (t' : ThreeDMTriple),
        t' ∈ M → t'.w = (varOccs φ v)[j'] → φ.length ≤ t'.y := by
  obtain ⟨hcl, -, -⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  set O := varOccs φ v
  set d := O.length
  have hd : 1 ≤ d := one_le_length_varOccs hcl hv
  have hsz : (reduce φ).size = 3 * φ.length := by rw [reduce_of_syntaxCheck hs]
  have hiter : ∀ (j : ℕ) (hj : j < d),
      (∃ t ∈ M, t.w = O[j] ∧ φ.length ≤ t.y) →
      ∀ (r : ℕ) (t' : ThreeDMTriple), t' ∈ M →
        t'.w = O[(j + r) % d]'(Nat.mod_lt _ (by omega)) → φ.length ≤ t'.y := by
    intro j hj hex r
    induction r with
    | zero =>
      intro t' ht'M ht'w
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hj] at ht'w
      obtain ⟨t, htM, htw, hty⟩ := hex
      have hMnd1 : (M.map ThreeDMTriple.w).Nodup :=
        (perm_range_iff_nodup_length_lt.mp hM.perm_w).1
      exact (List.inj_on_of_nodup_map hMnd1 htM ht'M (htw.trans ht'w.symm)) ▸ hty
    | succ r ih =>
      intro t' ht'M ht'w
      have hkr : (j + r) % d < d := Nat.mod_lt _ (by omega)
      have hlt_s : O[(j + r) % d]'hkr < (reduce φ).size :=
        hsz ▸ (mem_varOccs.mp (List.getElem_mem hkr)).1
      obtain ⟨s, hsM, hsw⟩ :=
        List.mem_map.mp (hM.perm_w.symm.subset (List.mem_range.mpr hlt_s))
      have hmod_eq : ((j + r) % d + 1) % d = (j + (r + 1)) % d := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have ht'w' : t'.w = O[((j + r) % d + 1) % d]'(Nat.mod_lt _ (by omega)) := by
        simpa only [hmod_eq] using ht'w
      exact false_of_prev_false hs hM hkr ⟨s, hsM, hsw, ih s hsM hsw⟩ ht'M ht'w'
  intro j hj hex j' hj' t' ht'M ht'w
  have hmod : (j + (d - j + j')) % d = j' := by
    rw [show j + (d - j + j') = d + j' by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj']
  exact hiter j hj hex (d - j + j') t' ht'M (by simpa only [hmod] using ht'w)

private theorem clause_unique_true_var {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {M : List ThreeDMTriple} (hM : IsThreeDM (reduce φ) M)
    {i o₀ v₀ v : ℕ} (hi : i < φ.length) {t₀ : ThreeDMTriple} (ht₀M : t₀ ∈ M)
    (ht₀_eq : t₀ = ⟨o₀, o₀, o₀ / 3⟩) (ht₀3 : t₀.y = i) (ho₀_var : occVar φ o₀ = v₀)
    (hv : v ∈ φ[i].map Prod.fst) (hσv : ∃ t' ∈ M, t'.y < φ.length ∧ occVar φ t'.w = v) :
    v = v₀ := by
  obtain ⟨hcl, -, -⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  have hsz : (reduce φ).size = 3 * φ.length := by rw [reduce_of_syntaxCheck hs]
  have hMnd3 : (M.map ThreeDMTriple.y).Nodup :=
    (perm_range_iff_nodup_length_lt.mp hM.perm_y).1
  obtain ⟨t', ht'M, ht'lt, ht'var⟩ := hσv
  obtain ⟨p', hp', ho_lt, ho_var, -⟩ := exists_occ_of_mem_clause_vars hcl hi hv
  set o := 3 * i + p'
  have hv_dv : v ∈ φ.distinctVars := ho_var ▸ mem_distinctVars_of_occVar hcl ho_lt
  obtain ⟨t_o, ht_oM, ht_ow⟩ : ∃ t_o ∈ M, t_o.w = o :=
    List.mem_map.mp (hM.perm_w.symm.subset (List.mem_range.mpr (hsz ▸ ho_lt)))
  have ht_o_lt : t_o.y < φ.length := by
    by_contra hge
    push Not at hge
    obtain ⟨j, hj, hOj⟩ := List.getElem_of_mem (mem_varOccs.mpr ⟨ho_lt, ho_var⟩)
    have ht'w_lt : t'.w < 3 * φ.length := hsz ▸ (hM.lt_size ht'M).1
    obtain ⟨j', hj', hOj'⟩ := List.getElem_of_mem (mem_varOccs.mpr ⟨ht'w_lt, ht'var⟩)
    have := all_false_of_exists_false hs hM hv_dv j hj ⟨t_o, ht_oM, hOj.symm ▸ ht_ow, hge⟩
      j' hj' t' ht'M hOj'.symm
    omega
  obtain ⟨w, _, ht_og⟩ := List.mem_flatMap.mp (subset_varGadget_of_isThreeDM hs hM ht_oM)
  obtain ⟨o', _, ht_o_eq⟩ := mem_trueTriples.mp (mem_trueTriples_of_y_lt ht_og ht_o_lt)
  have ho'_eq : o' = o := (by rw [ht_o_eq] : t_o.w = o').symm.trans ht_ow
  have ht_o3 : t_o.y = i := by
    rw [ht_o_eq, ho'_eq]
    dsimp only
    omega
  have heq_t : t_o = t₀ := List.inj_on_of_nodup_map hMnd3 ht_oM ht₀M (ht_o3.trans ht₀3.symm)
  have ho_eq : o = o₀ := by
    have h1 : t_o.w = t₀.w := congrArg ThreeDMTriple.w heq_t
    rw [ht_ow, ht₀_eq] at h1
    exact h1
  rw [← ho_var, ho_eq, ho₀_var]

/-- **3-dimensional matchings give exact-one assignments.** -/
private theorem oneSatisfiable_of_mem {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (h : reduce φ ∈ ThreeDM) : φ.OneSatisfiable := by
  classical
  obtain ⟨hcl, hpos, -⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  rw [OneSAT.positiveCheck_iff] at hpos
  obtain ⟨-, M, hM⟩ := h
  set m := φ.length with hm
  have hsz : (reduce φ).size = 3 * m := by rw [reduce_of_syntaxCheck hs]
  let σ : ℕ → Bool := fun v => decide (∃ t ∈ M, t.y < m ∧ occVar φ t.w = v)
  refine ⟨σ, ?_⟩
  simp only [CNF.evalOne, List.all_eq_true, Clause.evalOne, beq_iff_eq]
  intro c hc
  rw [countP_eval_eq (hpos c hc)]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hcl3 : φ[i].length = 3 := (hcl _ hc).1
  obtain ⟨t₀, ht₀M, ht₀3⟩ : ∃ t₀ ∈ M, t₀.y = i :=
    List.mem_map.mp (hM.perm_y.symm.subset (List.mem_range.mpr (by omega : i < (reduce φ).size)))
  obtain ⟨v₀, _, ht₀g⟩ := List.mem_flatMap.mp (subset_varGadget_of_isThreeDM hs hM ht₀M)
  obtain ⟨o₀, ho₀, ht₀_eq⟩ := mem_trueTriples.mp (mem_trueTriples_of_y_lt ht₀g (by omega))
  have ho₀_lt : o₀ < 3 * m := (mem_varOccs.mp ho₀).1
  have ho₀_var : occVar φ o₀ = v₀ := (mem_varOccs.mp ho₀).2
  have ho₀_div : o₀ / 3 = i := by
    have : t₀.y = o₀ / 3 := by rw [ht₀_eq]
    omega
  have hv₀_mem : v₀ ∈ φ[i].map Prod.fst := by
    rw [← ho₀_var, occVar_eq hcl hi (by omega : o₀ % 3 < 3) (by omega)]
    exact List.mem_map.mpr ⟨φ[i][o₀ % 3]'(by omega), List.getElem_mem (by omega), rfl⟩
  have hσv₀ : σ v₀ = true :=
    decide_eq_true ⟨t₀, ht₀M, by omega, by rw [ht₀_eq]; exact ho₀_var⟩
  exact countP_eq_one_of_unique (hcl _ hc).2 hv₀_mem hσv₀ fun v hv hσv =>
    clause_unique_true_var hs hM hi ht₀M ht₀_eq ht₀3 ho₀_var hv (of_decide_eq_true hσv)

private theorem perm_cycle_succ (O : List ℕ) :
    ((List.range O.length).map fun j => O.getD ((j + 1) % O.length) 0).Perm O := by
  cases O with
  | nil => simp
  | cons a t =>
    have hlen : (a :: t).length = t.length + 1 := rfl
    rw [hlen, List.range_succ, List.map_append, List.map_singleton]
    have hlast : (a :: t).getD ((t.length + 1) % (t.length + 1)) 0 = a := by
      simp [Nat.mod_self]
    rw [hlast]
    have hinit :
        (List.range t.length).map (fun j => (a :: t).getD ((j + 1) % (t.length + 1)) 0) = t := by
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.length_map, List.length_range] at hj
      simp only [List.getElem_map, List.getElem_range,
        Nat.mod_eq_of_lt (by omega : j + 1 < t.length + 1)]
      rw [List.getD_eq_getElem (a :: t) 0 (by simp; omega)]
      simp
    rw [hinit]
    simpa only [List.singleton_append] using List.perm_append_comm (l₁ := t) (l₂ := [a])

private theorem perm_filter_append_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p ++ l.filter fun x => !p x).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a

private theorem map_getD_range_eq (O : List ℕ) :
    (List.range O.length).map (fun j => O.getD j 0) = O := by
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem O 0 hj]

/-- Under an assignment `σ` satisfying exactly one variable per clause of a distinct-variable
exact-`3`-CNF `φ`, dividing true occurrence indices by `3` permutes `List.range φ.length`. -/
private theorem trueOccs_map_div_three_perm {φ : CNF ℕ} (σ : ℕ → Bool)
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    (hone : ∀ i (hi : i < φ.length), (φ[i].map Prod.fst).countP σ = 1) :
    (((List.range (3 * φ.length)).filter fun o => σ (occVar φ o)).map (· / 3)).Perm
      (List.range φ.length) := by
  classical
  set T_occ := (List.range (3 * φ.length)).filter fun o => σ (occVar φ o)
  have hT_nodup : T_occ.Nodup := List.nodup_range.filter _
  refine perm_range_iff_count.mpr ⟨fun x hx => ?_, fun i hi => ?_⟩
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    have hlt : o < 3 * φ.length := List.mem_range.mp (List.mem_filter.mp ho).1
    omega
  · have hcl3 : φ[i].length = 3 := (hcl _ (List.getElem_mem hi)).1
    obtain ⟨v, hv, hσv, huniq⟩ := existsUnique_of_countP_eq_one (hone i hi)
    obtain ⟨p, hp, ho₀_lt, ho₀_var, hvp⟩ := exists_occ_of_mem_clause_vars hcl hi hv
    set o₀ := 3 * i + p
    have ho₀_T : o₀ ∈ T_occ :=
      List.mem_filter.mpr ⟨List.mem_range.mpr ho₀_lt, by rw [ho₀_var]; exact hσv⟩
    rw [count_map_eq_card_filter_toFinset hT_nodup (· / 3) i]
    refine Finset.card_eq_one.mpr ⟨o₀, Finset.ext fun o => ?_⟩
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hoT, hdiv⟩ => ?_, fun h => h ▸ ⟨ho₀_T, by omega⟩⟩
    have ho_lt : o < 3 * φ.length := List.mem_range.mp (List.mem_filter.mp hoT).1
    have hσo : σ (occVar φ o) = true := (List.mem_filter.mp hoT).2
    have heq : occVar φ o = (φ[i][o % 3]'(by omega)).1 :=
      occVar_eq hcl hi (by omega) (by omega)
    have hv_mem : occVar φ o ∈ φ[i].map Prod.fst := by
      rw [heq]
      exact List.mem_map.mpr ⟨φ[i][o % 3]'(by omega), List.getElem_mem (by omega), rfl⟩
    have hveq : occVar φ o = v := huniq _ hv_mem hσo
    have hmod_eq : o % 3 = p := by
      rw [heq, ← hvp] at hveq
      have hnd : (φ[i].map Prod.fst).Nodup := (hcl _ (List.getElem_mem hi)).2
      have hget : (φ[i].map Prod.fst)[o % 3]'(by simp [hcl3]; omega) =
          (φ[i].map Prod.fst)[p]'(by simp [hcl3]; omega) := by
        simpa only [List.getElem_map] using hveq
      exact (List.Nodup.getElem_inj_iff hnd).mp hget
    omega

private theorem map_add_idxOf_eq {l : List ℕ} (hl : l.Nodup) (m : ℕ) :
    (l.map fun o => m + l.idxOf o) = (List.range l.length).map (m + ·) := by
  have hidx : l.map l.idxOf = List.range l.length :=
    List.ext_getElem (by simp) fun j hj _ => by
      simp only [List.length_map] at hj
      simp [hl.idxOf_getElem]
  rw [show (l.map fun o => m + l.idxOf o) = (l.map l.idxOf).map (m + ·) by
    simp [List.map_map, Function.comp_def], hidx]

private def varMatch (φ : CNF ℕ) (σ : ℕ → Bool) (F_occ : List ℕ) (v : ℕ) : List ThreeDMTriple :=
  let O := varOccs φ v
  if σ v then trueTriples O
  else (List.range O.length).map fun j =>
    ⟨O.getD j 0, O.getD ((j + 1) % O.length) 0, φ.length + F_occ.idxOf (O.getD j 0)⟩

private theorem varMatch_subset_varGadget {φ : CNF ℕ} {σ : ℕ → Bool}
    (hF_len : ((List.range (3 * φ.length)).filter fun o => !σ (occVar φ o)).length =
      2 * φ.length)
    {v : ℕ} {t : ThreeDMTriple}
    (ht : t ∈ varMatch φ σ ((List.range (3 * φ.length)).filter fun o => !σ (occVar φ o)) v) :
    t ∈ varGadget φ v := by
  set F_occ := (List.range (3 * φ.length)).filter fun o => !σ (occVar φ o)
  dsimp only [varMatch] at ht
  split_ifs at ht with hσv
  · exact List.mem_append_left _ ht
  · refine List.mem_append_right _ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have hj_lt : j < (varOccs φ v).length := List.mem_range.mp hj
    have hOj_mem : (varOccs φ v).getD j 0 ∈ varOccs φ v := by
      rw [List.getD_eq_getElem _ _ hj_lt]
      exact List.getElem_mem hj_lt
    have hOj_F : (varOccs φ v).getD j 0 ∈ F_occ := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (mem_varOccs.mp hOj_mem).1, ?_⟩
      rw [(mem_varOccs.mp hOj_mem).2]
      simp [hσv]
    exact mem_falseTriples.mpr ⟨j, hj_lt, F_occ.idxOf ((varOccs φ v).getD j 0),
      hF_len ▸ List.idxOf_lt_length_of_mem hOj_F, rfl⟩

private theorem varMatch_map_y_eq (φ : CNF ℕ) (σ : ℕ → Bool) (F_occ : List ℕ) (v : ℕ) :
    (varMatch φ σ F_occ v).map ThreeDMTriple.y =
      (varOccs φ v).map fun o => if σ (occVar φ o) then o / 3 else φ.length + F_occ.idxOf o := by
  dsimp only [varMatch]
  split_ifs with hσv
  · simp only [trueTriples, List.map_map, Function.comp_def]
    refine List.map_congr_left fun o ho => ?_
    simp only [(mem_varOccs.mp ho).2, hσv, ↓reduceIte]
  · simp only [List.map_map, Function.comp_def]
    conv_rhs => rw [← map_getD_range_eq (varOccs φ v), List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj_lt : j < (varOccs φ v).length := List.mem_range.mp hj
    have hmem : (varOccs φ v).getD j 0 ∈ varOccs φ v := by
      rw [List.getD_eq_getElem _ _ hj_lt]
      exact List.getElem_mem hj_lt
    simp only [Function.comp_def, (mem_varOccs.mp hmem).2, hσv, Bool.false_eq_true, ↓reduceIte]

private theorem varMatch_map_w_eq (φ : CNF ℕ) (σ : ℕ → Bool) (F_occ : List ℕ) (v : ℕ) :
    (varMatch φ σ F_occ v).map ThreeDMTriple.w = varOccs φ v := by
  dsimp only [varMatch]
  split_ifs
  · simp [trueTriples, List.map_map, Function.comp_def]
  · simp only [List.map_map, Function.comp_def, map_getD_range_eq]

private theorem varMatch_map_x_perm (φ : CNF ℕ) (σ : ℕ → Bool) (F_occ : List ℕ) (v : ℕ) :
    ((varMatch φ σ F_occ v).map ThreeDMTriple.x).Perm (varOccs φ v) := by
  dsimp only [varMatch]
  split_ifs
  · simp [trueTriples, List.map_map, Function.comp_def]
  · simpa only [List.map_map, Function.comp_def] using perm_cycle_succ (varOccs φ v)

/-- **Exact-one assignments give 3-dimensional matchings.** -/
private theorem mem_of_oneSatisfiable {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) (h : φ.OneSatisfiable) :
    reduce φ ∈ ThreeDM := by
  classical
  obtain ⟨hcl, hpos, -⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  rw [OneSAT.positiveCheck_iff] at hpos
  obtain ⟨σ, hσ⟩ := h
  set m := φ.length with hm
  have hone : ∀ i (hi : i < m), (φ[i].map Prod.fst).countP σ = 1 := fun i hi => by
    have := List.all_eq_true.mp hσ _ (List.getElem_mem hi)
    simpa [Clause.evalOne, countP_eval_eq (hpos _ (List.getElem_mem hi))] using this
  let T_occ := (List.range (3 * m)).filter fun o => σ (occVar φ o)
  let F_occ := (List.range (3 * m)).filter fun o => !σ (occVar φ o)
  have hT_map_perm : (T_occ.map (· / 3)).Perm (List.range m) :=
    trueOccs_map_div_three_perm σ hcl hone
  have hT_len : T_occ.length = m := by
    simpa only [List.length_map, List.length_range] using hT_map_perm.length_eq
  have hF_len : F_occ.length = 2 * m := by
    have hlen := (perm_filter_append_not (List.range (3 * m)) (fun o => σ (occVar φ o))).length_eq
    rw [List.length_append, List.length_range] at hlen
    change T_occ.length + F_occ.length = 3 * m at hlen
    omega
  have hF_map_perm :
      (F_occ.map fun o => m + F_occ.idxOf o).Perm ((List.range (2 * m)).map (m + ·)) := by
    rw [map_add_idxOf_eq (List.nodup_range.filter _) m, hF_len]
  let M := φ.distinctVars.flatMap (varMatch φ σ F_occ)
  refine ⟨fun t ht => by
      have := lt_size_of_mem_reduce hs ht
      simpa only [reduce_of_syntaxCheck hs] using this, M, ?_⟩
  rw [reduce_of_syntaxCheck hs]
  refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, htv⟩ := List.mem_flatMap.mp ht
    exact List.mem_flatMap.mpr ⟨v, hv, varMatch_subset_varGadget hF_len htv⟩
  · have hfst : M.map ThreeDMTriple.w = (φ.distinctVars.map (varOccs φ)).flatten := by
      rw [List.map_flatMap, List.flatten_eq_flatMap, List.flatMap_map]
      exact List.flatMap_congr fun v _ => varMatch_map_w_eq φ σ F_occ v
    exact hfst ▸ perm_flatten_varOccs hcl
  · refine List.Perm.trans ?_ (perm_flatten_varOccs hcl)
    rw [List.map_flatMap, List.flatten_eq_flatMap, List.flatMap_map]
    exact List.Perm.flatMap_left φ.distinctVars fun v _ => varMatch_map_x_perm φ σ F_occ v
  · let yOf : ℕ → ℕ := fun o => if σ (occVar φ o) then o / 3 else m + F_occ.idxOf o
    have htrd : M.map ThreeDMTriple.y = ((φ.distinctVars.map (varOccs φ)).flatten).map yOf := by
      rw [List.map_flatMap, List.map_flatten, List.map_map, List.flatten_eq_flatMap,
        List.flatMap_map]
      exact List.flatMap_congr fun v _ => varMatch_map_y_eq φ σ F_occ v
    rw [htrd]
    have hT_yOf : T_occ.map yOf = T_occ.map (· / 3) :=
      List.map_congr_left fun o ho => by simp [yOf, (List.mem_filter.mp ho).2]
    have hF_yOf : F_occ.map yOf = F_occ.map fun o => m + F_occ.idxOf o :=
      List.map_congr_left fun o ho => by
        simp [yOf, (by simpa using (List.mem_filter.mp ho).2 : σ (occVar φ o) = false)]
    refine (((perm_flatten_varOccs hcl).map yOf).trans
      ((perm_filter_append_not (List.range (3 * m))
        (fun o => σ (occVar φ o))).symm.map yOf)).trans ?_
    rw [List.map_append, hT_yOf, hF_yOf, show 3 * m = m + 2 * m by omega, List.range_add]
    exact hT_map_perm.append hF_map_perm

private theorem noInstance_notMem : noInstance ∉ ThreeDM := by
  rintro ⟨-, M, hM⟩
  have hlen : M.length = 1 := hM.length_eq
  obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (by omega : 0 < M.length)
  exact List.not_mem_nil (hM.subset_triples t ht)

/-- **Correctness of the reduction from `PositiveOneInExactThreeSATThree` to `ThreeDM`.** -/
theorem reduce_mem_iff (φ : CNF ℕ) :
    reduce φ ∈ ThreeDM ↔ φ ∈ PositiveOneInExactThreeSATThree := by
  rw [PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  by_cases hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · exact ⟨fun h => ⟨hs, oneSatisfiable_of_mem hs h⟩, fun h => mem_of_oneSatisfiable hs h.2⟩
  · simpa [reduce, hs] using noInstance_notMem

end ThreeDM

private theorem perm_range_of_card_filter_eq_one {S : Finset ThreeDMTriple} {q : ℕ}
    (f : ThreeDMTriple → ℕ) (hbound : ∀ t ∈ S, f t < q)
    (hcard : ∀ u < q, (S.filter fun t => f t = u).card = 1) :
    (S.toList.map f).Perm (List.range q) := by
  refine perm_range_iff_count.mpr ⟨fun x hx => ?_, fun u hu => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hbound t (Finset.mem_toList.mp ht)
  · rw [ThreeDM.count_map_eq_card_filter_toFinset S.nodup_toList f u, Finset.toList_toFinset]
    exact hcard u hu

/-- `ThreeDM` belongs to NP under unary encoding. -/
theorem ThreeDM_mem_NP : ThreeDM ∈ NP encThreeDM := by
  classical
  convert mem_NP_of_subsetWitness (enc := encThreeDM) (encγ := encThreeDMTriple)
    (vs := ThreeDMInstance.triples) (check := ThreeDM.check)
    (P := fun inst S =>
      (∀ t ∈ inst.triples, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) ∧
      (∀ u < inst.size, (S.filter fun t => t.w = u).card = 1) ∧
      (∀ u < inst.size, (S.filter fun t => t.x = u).card = 1) ∧
      (∀ u < inst.size, (S.filter fun t => t.y = u).card = 1))
    (encThreeDM_triples_polyTime id')
    ThreeDM.computableInPolyTime_check
    (fun inst l hl _ => ThreeDM.check_iff inst l hl) using 1
  ext inst
  simp only [ThreeDM, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hbounds, M, hM⟩
    refine ⟨M.toFinset, fun t ht => hM.subset_triples t (List.mem_toFinset.mp ht), hbounds,
      fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · rw [← ThreeDM.count_map_eq_card_filter_toFinset hM.nodup ThreeDMTriple.w u]
      exact (perm_range_iff_count.mp hM.perm_w).2 u hu
    · rw [← ThreeDM.count_map_eq_card_filter_toFinset hM.nodup ThreeDMTriple.x u]
      exact (perm_range_iff_count.mp hM.perm_x).2 u hu
    · rw [← ThreeDM.count_map_eq_card_filter_toFinset hM.nodup ThreeDMTriple.y u]
      exact (perm_range_iff_count.mp hM.perm_y).2 u hu
  · rintro ⟨S, hS, hbounds, hc1, hc2, hc3⟩
    exact ⟨hbounds, S.toList, fun t ht => hS t (Finset.mem_toList.mp ht),
      perm_range_of_card_filter_eq_one ThreeDMTriple.w (fun t ht => (hbounds t (hS t ht)).1) hc1,
      perm_range_of_card_filter_eq_one ThreeDMTriple.x (fun t ht => (hbounds t (hS t ht)).2.1) hc2,
      perm_range_of_card_filter_eq_one ThreeDMTriple.y (fun t ht => (hbounds t (hS t ht)).2.2) hc3⟩

/-- `PositiveOneInExactThreeSATThree` reduces to `ThreeDM` in polynomial time. -/
theorem polyTimeReducible_PositiveOneInExactThreeSATThree_ThreeDM :
    PolyTimeReducible encCNF encThreeDM PositiveOneInExactThreeSATThree ThreeDM :=
  ⟨ThreeDM.reduce, ThreeDM.computableInPolyTime_reduce,
    fun φ => (ThreeDM.reduce_mem_iff φ).symm⟩

/-- `ThreeDM` is NP-hard under unary encoding. -/
theorem ThreeDM_npHard : NPHard encThreeDM ThreeDM :=
  PositiveOneInExactThreeSATThree_npHard.trans
    polyTimeReducible_PositiveOneInExactThreeSATThree_ThreeDM

/-- **3-Dimensional Matching is NP-complete** under unary encoding. -/
theorem ThreeDM_npComplete : NPComplete encThreeDM ThreeDM :=
  ⟨ThreeDM_mem_NP, ThreeDM_npHard⟩

end Cslib.Complexity
