/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Ordered.Problems.CNF
public import CslibFrontier.Logics.FirstOrder.Ordered.Problems.SizedGraph
import CslibFrontier.Logics.FirstOrder.Ordered.Projection.Tagged
import CslibFrontier.Tactic.FirstOrder
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Quantifier-free projection from ordered `SAT` to `IndependentSet`, `Clique`, and `VertexCover`

On unordered finite structures, `FO.cnf.SAT` cannot reduce to `FO.sizedGraph.IndependentSet` on all
inputs because singleton structures collapse (`FO.cnf.not_reduces_SAT_IndependentSet`). On
canonically ordered structures (`2 ≤ n`), the endpoint constants `0` and `max` in
`qfNumericLanguage` (without `BIT`) suffice to build a **quantifier-free projection** of dimension
`4` from `Ordered.SAT` to `Ordered.IndependentSet`.

Each vertex tuple `u : Fin 4 → Fin n` has coordinates `(role, c, x, s)`:
* For each clause `c : Fin n`, the block `{u | u 0 = 0 ∧ u 1 = c}` is a clique of candidate literal
  occurrences `(0, c, x, s)`, where `s = 0` represents positive occurrence `pos(c, x)` and `s = max`
  represents negative occurrence `neg(c, x)`.
* The remaining tuples `{u | u 0 ≠ 0}` form one additional clique containing the distinguished
  anchor `anchor = (max, 0, 0, 0)`. Every non-anchor tuple in `{u | u 0 ≠ 0}` is joined to all
  clause-block vertices, while `anchor` is joined to `(0, c, x, 0)` iff `¬ pos(c, x)`, to
  `(0, c, x, max)` iff `¬ neg(c, x)`, and to `(0, c, x, s)` unconditionally for `s ∉ {0, max}`.
* Between distinct clause blocks, `(0, c₁, x, 0)` is joined to `(0, c₂, x, max)` to forbid
  assigning complementary truth values to variable `x`.
* The unary `size` relation holds on `(0, c, 0, 0)` for all `c : Fin n` and on `anchor`, asking for
  an independent set of cardinality `n + 1`. Any independent set of size `n + 1` meets each of the
  `n + 1` cliques in exactly one vertex, forcing `anchor` into the set (since `n ≥ 2`) and selecting
  one satisfied literal from every clause consistently.

Composing with the dimension-1 `sizedGraph` projections yields `SAT ≤_qfp Clique` and
`SAT ≤_qfp VertexCover`.

## Main definitions

* `Cslib.Logic.FO.Ordered.satToIndependentSetFormula`,
  `Cslib.Logic.FO.Ordered.satToIndependentSetInterpretation`: dimension-4 `BIT`-free quantifier-free
  projection from `Ordered.SAT` to `Ordered.IndependentSet`.

## Main results

* `Cslib.Logic.FO.Ordered.isQFProjection_satToIndependentSetInterpretation`:
  `satToIndependentSetInterpretation` is a quantifier-free projection (`IsQFProjection`).
* `Cslib.Logic.FO.Ordered.mem_IndependentSet_satToIndependentSetInterpretation`,
  `Cslib.Logic.FO.Ordered.sat_qfProjectionReduces_IndependentSet`: `Ordered.SAT` quantifier-free
  projection reduces to `Ordered.IndependentSet`.
* `Cslib.Logic.FO.Ordered.sat_qfProjectionReduces_Clique`,
  `Cslib.Logic.FO.Ordered.sat_qfProjectionReduces_VertexCover`: transitive `≤_qfp` reductions to
  `Ordered.Clique` and `Ordered.VertexCover`.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972]
* [N. Immerman, *Descriptive Complexity*][Immerman1999]
* [N. Immerman and S. Landau, *The Complexity of Iterated Multiplication*][ImmermanLandau1995],
  Definition 3.6 and Proposition 3.7.
-/

public section

namespace Cslib.Logic.FO.Ordered

open FirstOrder Language Structure CategoryTheory

section SatToIndependentSet

private def isAnchorAt {r : ℕ} (i : Fin r) : qfNumericLanguage.Formula (Fin r × Fin 4) :=
  QFNumeric.isMax (i, 0) ⊓
    (QFNumeric.isZero (i, 1) ⊓ (QFNumeric.isZero (i, 2) ⊓ QFNumeric.isZero (i, 3)))

private def conflictGuard : qfNumericLanguage.Formula (Fin 2 × Fin 4) :=
  QFNumeric.varEq (0, 2) (1, 2) ⊓
    (QFNumeric.isZero (0, 3) ⊓ QFNumeric.isMax (1, 3))

private def sizeClauseGuard : qfNumericLanguage.Formula (Fin 1 × Fin 4) :=
  QFNumeric.isZero (0, 0) ⊓ (QFNumeric.isZero (0, 2) ⊓ QFNumeric.isZero (0, 3))

private def anchorToClauseFormula :
    ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin 4) :=
  .branch (QFNumeric.isZero (1, 3))
    (.negLit FO.cnf.pos ![(1, 1), (1, 2)])
    (.branch (QFNumeric.isMax (1, 3))
      (.negLit FO.cnf.neg ![(1, 1), (1, 2)])
      (.const true))

/-- Quantifier-free projection formulas for the dimension-4 `SAT → IndependentSet` reduction. -/
def satToIndependentSetFormula :
    ∀ {r : ℕ}, FO.sizedGraph.Relations r →
      ProjectionFormula qfNumericLanguage FO.cnf (Fin r × Fin 4)
  | _, .adj =>
    .branch (QFNumeric.isZero (0, 0))
      (.branch (QFNumeric.isZero (1, 0))
        (.branch (QFNumeric.varEq (0, 1) (1, 1))
          (.const true)
          (.guardAnd conflictGuard (.const true)))
        (.const false))
      (.branch (QFNumeric.isZero (1, 0))
        (.branch (isAnchorAt (0 : Fin 2)) anchorToClauseFormula (.const true))
        (.const true))
  | _, .size =>
    .branch sizeClauseGuard (.const true) (.guardAnd (isAnchorAt (0 : Fin 1)) (.const true))

/-- Dimension-4 full-tuple interpretation reducing `Ordered.SAT` to `Ordered.IndependentSet`
without `BIT`. -/
noncomputable def satToIndependentSetInterpretation :
    FullTupleInterpretation FO.cnf FO.sizedGraph 4 :=
  FullTupleInterpretation.ofQFProjection satToIndependentSetFormula

theorem isQFProjection_satToIndependentSetInterpretation :
    satToIndependentSetInterpretation.IsQFProjection := by
  fo_qf [satToIndependentSetInterpretation, satToIndependentSetFormula, isAnchorAt, conflictGuard,
    sizeClauseGuard, anchorToClauseFormula]

/-! ### Tuple-level structure and clique-partition proof -/

private def anchorTuple (n : ℕ) [Fact (2 ≤ n)] : Fin 4 → Fin n :=
  ![QFNumeric.maxFin n, 0, 0, 0]

private def sizeRep {n : ℕ} [Fact (2 ≤ n)] : Option (Fin n) → (Fin 4 → Fin n)
  | some c => ![0, c, 0, 0]
  | none => anchorTuple n

private def blockOf {n : ℕ} [Fact (2 ≤ n)] (u : Fin 4 → Fin n) : Option (Fin n) :=
  if u 0 = 0 then some (u 1) else none

private theorem tuple4_ext {α : Type*} {u v : Fin 4 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private theorem eq_anchorTuple_iff {n : ℕ} [Fact (2 ≤ n)] (u : Fin 4 → Fin n) :
    (u 0 = QFNumeric.maxFin n ∧ (u 1 = 0 ∧ (u 2 = 0 ∧ u 3 = 0))) ↔ u = anchorTuple n :=
  ⟨fun ⟨h0, h1, h2, h3⟩ => tuple4_ext h0 h1 h2 h3, fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem realize_isAnchorAt {n r : ℕ} [Fact (2 ≤ n)] (i : Fin r)
    (u : Fin r → Fin 4 → Fin n) :
    (isAnchorAt i).Realize (fun p : Fin r × Fin 4 => u p.1 p.2) ↔ u i = anchorTuple n := by
  fo_simp [isAnchorAt, eq_anchorTuple_iff]

private theorem realize_anchorToClause {n : ℕ} [Fact (2 ≤ n)] [FO.cnf.Structure (Fin n)]
    (u v : Fin 4 → Fin n) :
    anchorToClauseFormula.toFormula.Realize (fun p : Fin 2 × Fin 4 => (![u, v] p.1) p.2) ↔
      (v 3 = 0 ∧ ¬ RelMap FO.cnf.pos ![v 1, v 2]) ∨
        (v 3 ≠ 0 ∧ ((v 3 = QFNumeric.maxFin n ∧ ¬ RelMap FO.cnf.neg ![v 1, v 2]) ∨
          v 3 ≠ QFNumeric.maxFin n)) := by
  fo_simp [anchorToClauseFormula]

private theorem relMap_size_iff (M : Structure FO.cnf) (u : Fin 4 → Fin M.size) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.size ![u] ↔
      (u 0 = 0 ∧ u 2 = 0 ∧ u 3 = 0) ∨ u = anchorTuple M.size := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, sizeClauseGuard,
    isAnchorAt, eq_anchorTuple_iff]
  exact ⟨fun h => h.imp_right And.right,
    fun h => h.elim .inl fun h => .inr ⟨fun hc => QFNumeric.zero_ne_maxFin (h ▸ hc.1).symm, h⟩⟩

private theorem ncard_size_satToIndependentSet (M : Structure FO.cnf) :
    {u : Fin 4 → Fin M.size |
      (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.size ![u]}.ncard =
      Nat.card (Option (Fin M.size)) := by
  have hne : (anchorTuple M.size) 0 ≠ 0 := QFNumeric.zero_ne_maxFin.symm
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun x => blockOf x.val
      invFun := fun o => ⟨sizeRep o, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Set.mem_ofPred_eq, relMap_size_iff]
    cases o with
    | some c => exact .inl ⟨rfl, rfl, rfl⟩
    | none => exact .inr rfl
  · rintro ⟨u, hu⟩
    rw [Set.mem_ofPred_eq, relMap_size_iff] at hu
    apply Subtype.ext
    rcases hu with ⟨h0, h2, h3⟩ | rfl
    · simp only [blockOf, h0, ↓reduceIte, sizeRep]
      exact tuple4_ext h0.symm rfl h2.symm h3.symm
    · simp [blockOf, hne, sizeRep]
  · rintro (_ | c) <;> simp [blockOf, sizeRep, hne]

private theorem adj_same_clause (M : Structure FO.cnf) {u v : Fin 4 → Fin M.size}
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) (h1 : u 1 = v 1) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v] := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0, hv0, h1]

private theorem adj_top_block (M : Structure FO.cnf) {u v : Fin 4 → Fin M.size}
    (hu0 : u 0 ≠ 0) (hv0 : v 0 ≠ 0) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v] := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0, hv0]

private theorem adj_junk_to_clause (M : Structure FO.cnf) {u v : Fin 4 → Fin M.size}
    (hu0 : u 0 ≠ 0) (huan : u ≠ anchorTuple M.size) (hv0 : v 0 = 0) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v] := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0, hv0,
    realize_isAnchorAt (0 : Fin 2) ![u, v], huan]

private theorem adj_anchor_to_clause_iff (M : Structure FO.cnf) {v : Fin 4 → Fin M.size}
    (hv0 : v 0 = 0) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj
        ![anchorTuple M.size, v] ↔
      (v 3 = 0 ∧ ¬ RelMap (M := M) FO.cnf.pos ![v 1, v 2]) ∨
        (v 3 ≠ 0 ∧ ((v 3 = QFNumeric.maxFin M.size ∧ ¬ RelMap (M := M) FO.cnf.neg ![v 1, v 2]) ∨
          v 3 ≠ QFNumeric.maxFin M.size)) := by
  have han0 : (anchorTuple M.size) 0 ≠ 0 := QFNumeric.zero_ne_maxFin.symm
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, han0, hv0,
    realize_isAnchorAt (0 : Fin 2) ![anchorTuple M.size, v], realize_anchorToClause]

private theorem not_adj_clause_to_top (M : Structure FO.cnf) {u v : Fin 4 → Fin M.size}
    (hu0 : u 0 = 0) (hv0 : v 0 ≠ 0) :
    ¬ (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v] := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, hu0, hv0]

private theorem adj_clause_to_clause_iff (M : Structure FO.cnf) {u v : Fin 4 → Fin M.size}
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v] ↔
      u 1 = v 1 ∨ (u 1 ≠ v 1 ∧ u 2 = v 2 ∧ u 3 = 0 ∧ v 3 = QFNumeric.maxFin M.size) := by
  fo_simp [satToIndependentSetInterpretation, satToIndependentSetFormula, conflictGuard, hu0, hv0]

private def pickTuple {n : ℕ} [Fact (2 ≤ n)] (b : Fin n → Bool) (x : Fin n → Fin n) :
    Option (Fin n) → (Fin 4 → Fin n)
  | some c => ![0, c, x c, if b c then 0 else QFNumeric.maxFin n]
  | none => anchorTuple n

private theorem blockOf_pickTuple {n : ℕ} [Fact (2 ≤ n)] (b : Fin n → Bool) (x : Fin n → Fin n)
    (o : Option (Fin n)) : blockOf (pickTuple b x o) = o := by
  cases o with
  | some c => simp [pickTuple, blockOf]
  | none => simp [pickTuple, blockOf, anchorTuple, QFNumeric.zero_ne_maxFin.symm]

private theorem pickTuple_spec {M : Structure FO.cnf} {A : Fin M.size → Prop}
    {b : Fin M.size → Bool} {x : Fin M.size → Fin M.size}
    (hlit : ∀ c, RelMap (M := M) (FO.cnf.lit (b c)) ![c, x c])
    (htrue : ∀ c, A (x c) ↔ b c = true) (c : Fin M.size) :
    ((pickTuple b x (some c)) 3 = 0 ∧
        RelMap (M := M) FO.cnf.pos ![c, (pickTuple b x (some c)) 2] ∧
        A ((pickTuple b x (some c)) 2)) ∨
      ((pickTuple b x (some c)) 3 = QFNumeric.maxFin M.size ∧
        RelMap (M := M) FO.cnf.neg ![c, (pickTuple b x (some c)) 2] ∧
        ¬ A ((pickTuple b x (some c)) 2)) := by
  have hl := hlit c
  cases hbc : b c
  · rw [hbc, FO.cnf.lit_false] at hl
    exact .inr ⟨by simp [pickTuple, hbc], hl,
      fun hAx => Bool.false_ne_true (hbc ▸ (htrue c).mp hAx)⟩
  · rw [hbc, FO.cnf.lit_true] at hl
    exact .inl ⟨by simp [pickTuple, hbc], hl, (htrue c).mpr hbc⟩

private theorem mem_independentSet_tupleStructure_iff (M : Structure FO.cnf) :
    (letI := satToIndependentSetInterpretation.tupleStructure M;
      Bundled.of (c := FO.sizedGraph.Structure) (Fin 4 → Fin M.size) ∈
        FO.sizedGraph.IndependentSet) ↔
      ∃ s : Set (Fin 4 → Fin M.size), s.ncard = Nat.card (Option (Fin M.size)) ∧
        s.Pairwise fun u v =>
          ¬ (satToIndependentSetInterpretation.tupleStructure M).RelMap
            FO.sizedGraph.adj ![u, v] := by
  change (∃ s : Set (Fin 4 → Fin M.size),
    s.ncard = {u | (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.size
      ![u]}.ncard ∧
    s.Pairwise fun u v =>
      ¬ (satToIndependentSetInterpretation.tupleStructure M).RelMap
        FO.sizedGraph.adj ![u, v]) ↔ _
  rw [ncard_size_satToIndependentSet M]

private theorem independentSet_tupleStructure_of_satisfiable (M : Structure FO.cnf)
    (hM : FO.cnf.Satisfiable M) :
    letI := satToIndependentSetInterpretation.tupleStructure M
    Bundled.of (c := FO.sizedGraph.Structure) (Fin 4 → Fin M.size) ∈
      FO.sizedGraph.IndependentSet := by
  obtain ⟨A, hA⟩ := hM
  choose b x hlit htrue using
    fun c => Prod.exists.mp ((FO.cnf.clauseSatisfied_iff A c).mp (hA c))
  have hf_inj : Function.Injective (pickTuple b x) :=
    Function.LeftInverse.injective (blockOf_pickTuple b x)
  rw [mem_independentSet_tupleStructure_iff]
  refine ⟨Set.range (pickTuple b x),
    by rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ], ?_⟩
  rintro _ ⟨o₁, rfl⟩ _ ⟨o₂, rfl⟩ hne hadj
  have ho_ne : o₁ ≠ o₂ := fun h => hne (congrArg (pickTuple b x) h)
  cases o₁ with
  | some c₁ =>
    cases o₂ with
    | some c₂ =>
      have hc_ne : c₁ ≠ c₂ := fun h => ho_ne (congrArg some h)
      rw [adj_clause_to_clause_iff M rfl rfl] at hadj
      obtain ⟨_, hx_eq, hs1, hs2⟩ := hadj.resolve_left hc_ne
      rcases pickTuple_spec (b := b) (x := x) hlit htrue c₁ with ⟨_, _, hA1⟩ | ⟨hbad, _, _⟩
      · rcases pickTuple_spec (b := b) (x := x) hlit htrue c₂ with ⟨hbad, _, _⟩ | ⟨_, _, hnA2⟩
        · exact QFNumeric.zero_ne_maxFin (hbad.symm.trans hs2)
        · exact hnA2 (hx_eq ▸ hA1)
      · exact QFNumeric.zero_ne_maxFin (hs1.symm.trans hbad)
    | none => exact not_adj_clause_to_top M rfl QFNumeric.zero_ne_maxFin.symm hadj
  | none =>
    cases o₂ with
    | none => exact ho_ne rfl
    | some c₂ =>
      rw [show pickTuple b x none = anchorTuple M.size from rfl,
        adj_anchor_to_clause_iff M (v := pickTuple b x (some c₂)) rfl] at hadj
      rcases pickTuple_spec (b := b) (x := x) hlit htrue c₂ with ⟨hs, hpos, _⟩ | ⟨hs, hneg, _⟩
      · exact hadj.elim (fun h => h.2 hpos) (fun h => h.1 hs)
      · rcases hadj with ⟨hz, _⟩ | ⟨_, ⟨_, hnneg⟩ | hnemax⟩
        · exact QFNumeric.zero_ne_maxFin (hz.symm.trans hs)
        · exact hnneg hneg
        · exact hnemax hs

private theorem blockOf_injective_on_indep (M : Structure FO.cnf)
    {s : Set (Fin 4 → Fin M.size)}
    (hind : s.Pairwise fun u v =>
      ¬ (satToIndependentSetInterpretation.tupleStructure M).RelMap FO.sizedGraph.adj ![u, v]) :
    Function.Injective (fun a : s => blockOf a.val) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ hblk
  by_contra hne
  have huv : u ≠ v := fun h => hne (Subtype.ext h)
  dsimp only [blockOf] at hblk
  by_cases hu0 : u 0 = 0 <;> by_cases hv0 : v 0 = 0
  · simp only [hu0, hv0, ↓reduceIte, Option.some.injEq] at hblk
    exact hind hu hv huv (adj_same_clause M hu0 hv0 hblk)
  · simp [hu0, hv0] at hblk
  · simp [hu0, hv0] at hblk
  · exact hind hu hv huv (adj_top_block M hu0 hv0)

private theorem satisfiable_of_independentSet_tupleStructure (M : Structure FO.cnf)
    (h : letI := satToIndependentSetInterpretation.tupleStructure M;
      Bundled.of (c := FO.sizedGraph.Structure) (Fin 4 → Fin M.size) ∈
        FO.sizedGraph.IndependentSet) :
    FO.cnf.Satisfiable M := by
  rw [mem_independentSet_tupleStructure_iff] at h
  obtain ⟨s, hs_card, hind⟩ := h
  obtain ⟨-, hsurj⟩ := (blockOf_injective_on_indep M hind).bijective_of_nat_card_le
    (by rw [Nat.card_coe_set_eq, hs_card])
  obtain ⟨⟨uTop, huTop⟩, hTopBlk⟩ := hsurj none
  have huTop0 : uTop 0 ≠ 0 := fun hz => by simp [blockOf, hz] at hTopBlk
  obtain ⟨⟨uZero, huZero⟩, hZeroBlk⟩ := hsurj (some 0)
  have huZero0 : uZero 0 = 0 := of_not_not fun hnz => by simp [blockOf, hnz] at hZeroBlk
  have han_mem : anchorTuple M.size ∈ s :=
    (of_not_not fun huan => hind huTop huZero (fun h => huTop0 (h ▸ huZero0))
      (adj_junk_to_clause M huTop0 huan huZero0) : uTop = anchorTuple M.size) ▸ huTop
  refine ⟨fun x => ∃ u ∈ s, u 0 = 0 ∧ u 2 = x ∧ u 3 = 0, fun c => ?_⟩
  obtain ⟨⟨v, hv⟩, hvBlk⟩ := hsurj (some c)
  have hv0 : v 0 = 0 := of_not_not fun hnz => by simp [blockOf, hnz] at hvBlk
  have hv1 : v 1 = c := by simpa [blockOf, hv0] using hvBlk
  have hnadj_an : ¬ (satToIndependentSetInterpretation.tupleStructure M).RelMap
      FO.sizedGraph.adj ![anchorTuple M.size, v] :=
    hind han_mem hv (fun h => QFNumeric.zero_ne_maxFin (hv0 ▸ congrFun h 0).symm)
  rw [adj_anchor_to_clause_iff M hv0, hv1] at hnadj_an
  by_cases hv3_zero : v 3 = 0
  · exact ⟨v 2, .inl ⟨of_not_not fun hnpos => hnadj_an (.inl ⟨hv3_zero, hnpos⟩),
      ⟨v, hv, hv0, rfl, hv3_zero⟩⟩⟩
  · by_cases hv3_max : v 3 = QFNumeric.maxFin M.size
    · refine ⟨v 2, .inr ⟨of_not_not fun hnneg => hnadj_an (.inr ⟨hv3_zero, .inl ⟨hv3_max, hnneg⟩⟩),
        fun ⟨u, hu, hu0, hu2, hu3⟩ => ?_⟩⟩
      have huv : u ≠ v :=
        fun h => QFNumeric.zero_ne_maxFin (hu3.symm.trans ((congrFun h 3).trans hv3_max))
      exact hind hu hv huv ((adj_clause_to_clause_iff M hu0 hv0).mpr
        ((em (u 1 = v 1)).imp_right fun hc => ⟨hc, hu2, hu3, hv3_max⟩))
    · exact False.elim (hnadj_an (.inr ⟨hv3_zero, .inr hv3_max⟩))

end SatToIndependentSet

/-- **Exact `IndependentSet` preservation of `satToIndependentSetInterpretation`**: on every ordered
`FO.cnf` structure `M`, the dimension-4 image belongs to `Ordered.IndependentSet` if and only if
`M ∈ Ordered.SAT`. -/
theorem mem_IndependentSet_satToIndependentSetInterpretation
    {hI : satToIndependentSetInterpretation.toDomainInterpretation.Admissible}
    (M : Structure FO.cnf) :
    satToIndependentSetInterpretation.toDomainInterpretation.map hI M ∈ IndependentSet ↔
      M ∈ SAT := by
  rw [satToIndependentSetInterpretation.mem_query_iff_tupleStructure
    FO.sizedGraph.isoClosed_IndependentSet (fun _ => Iff.rfl) (by decide) M, mem_SAT]
  exact ⟨satisfiable_of_independentSet_tupleStructure M,
    independentSet_tupleStructure_of_satisfiable M⟩

/-- **`Ordered.SAT` quantifier-free projection reduces to `Ordered.IndependentSet`**
(without `BIT`). -/
theorem sat_qfProjectionReduces_IndependentSet : QFProjectionReduces SAT IndependentSet :=
  QFProjectionReduces.of_qfProjection isQFProjection_satToIndependentSetInterpretation (by decide)
    fun M => (mem_IndependentSet_satToIndependentSetInterpretation M).symm

/-- **`Ordered.SAT` quantifier-free projection reduces to `Ordered.Clique`** (without `BIT`). -/
theorem sat_qfProjectionReduces_Clique : QFProjectionReduces SAT Clique :=
  sat_qfProjectionReduces_IndependentSet.trans independentSet_qfProjectionReduces_Clique

/-- **`Ordered.SAT` quantifier-free projection reduces to `Ordered.VertexCover`**
(without `BIT`). -/
theorem sat_qfProjectionReduces_VertexCover : QFProjectionReduces SAT VertexCover :=
  sat_qfProjectionReduces_IndependentSet.trans independentSet_qfProjectionReduces_VertexCover

end Cslib.Logic.FO.Ordered
