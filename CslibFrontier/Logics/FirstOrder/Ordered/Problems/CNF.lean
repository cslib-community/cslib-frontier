/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Ordered.Projection.Reduction
public import CslibFrontier.Logics.FirstOrder.Problems.CNF
import CslibFrontier.Foundations.Data.Set.Card
import CslibFrontier.Logics.FirstOrder.Ordered.Projection.Tagged
import CslibFrontier.Tactic.FirstOrder

/-!
# Canonical ordered CNF satisfiability and the `SAT ≤_qfp 3SAT` projection

Over `Cslib.Logic.FO.cnf` (binary relation symbols `pos(c, x)` and `neg(c, x)`), `Ordered.SAT` and
`Ordered.ThreeSAT` are the canonical ordered queries corresponding to `FO.cnf.SAT` and
`FO.cnf.ThreeSAT` on universes `Fin n` with `2 ≤ n`.

Unlike unordered structures — where splitting a clause of arbitrary width requires ordering its
literals — a canonically ordered CNF structure has `0`, `max`, and non-wrapping `succ` available in
`qfNumericLanguage` (without `BIT`). Using dimension `5` (`3` binary `{0, max}` tag coordinates
plus `2` payload coordinates `(c, x)`), `satToThreeSATInterpretation` chains two successor scans of
relay variables (`varPos c x` across positive literals `0 .. max` and `varNeg c x` across negative
literals `0 .. max`) into clauses of at most `3` literals, with inactive tuples padded by the
2-literal tautology `varX 0 ∨ ¬ varX 0`. Every output entry inspects at most one input literal, so
`Ordered.SAT` reduces to `Ordered.ThreeSAT` by a **quantifier-free projection**
(`sat_qfProjectionReduces_ThreeSAT`).

For existential second-order definability and native `NP` membership at `encStructure`, see
`CslibFrontier.Computability.Complexity.Fagin.Ordered.Problems`.

## Main definitions

* `Cslib.Logic.FO.Ordered.SAT`, `Cslib.Logic.FO.Ordered.ThreeSAT`: canonical ordered CNF and 3-CNF
  satisfiability queries over `FO.cnf`.
* `Cslib.Logic.FO.Ordered.satToThreeSATFormula`,
  `Cslib.Logic.FO.Ordered.satToThreeSATInterpretation`: dimension-5 `BIT`-free quantifier-free
  projection reducing `Ordered.SAT` to `Ordered.ThreeSAT`.

## Main results

* `Cslib.Logic.FO.Ordered.isQFProjection_satToThreeSATInterpretation`:
  `satToThreeSATInterpretation` is a quantifier-free projection (`IsQFProjection`).
* `Cslib.Logic.FO.Ordered.isThreeCNF_satToThreeSAT`: every image tuple names a clause of at most
  three literals on all inputs.
* `Cslib.Logic.FO.Ordered.mem_ThreeSAT_satToThreeSATInterpretation`,
  `Cslib.Logic.FO.Ordered.sat_qfProjectionReduces_ThreeSAT`: `Ordered.SAT` quantifier-free
  projection reduces to `Ordered.ThreeSAT`.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999], Chapter 7.
* [N. Immerman and S. Landau, *The Complexity of Iterated Multiplication*][ImmermanLandau1995],
  Definition 3.6.
-/

public section

namespace Cslib.Logic.FO.Ordered

open FirstOrder Language Structure CategoryTheory

/-- **Canonical ordered SAT**: an ordered `FO.cnf` structure belongs to `SAT` when some truth
assignment to `Fin M.size` satisfies every clause. -/
@[expose] def SAT : Query FO.cnf :=
  {M | FO.cnf.Satisfiable M}

/-- **Canonical ordered 3SAT**: an ordered `FO.cnf` structure belongs to `ThreeSAT` when every
clause has at most three literals and the structure is satisfiable. -/
@[expose] def ThreeSAT : Query FO.cnf :=
  {M | FO.cnf.IsThreeCNF M ∧ FO.cnf.Satisfiable M}

theorem mem_SAT {M : Structure FO.cnf} : M ∈ SAT ↔ FO.cnf.Satisfiable M :=
  Iff.rfl

theorem mem_ThreeSAT {M : Structure FO.cnf} :
    M ∈ ThreeSAT ↔ FO.cnf.IsThreeCNF M ∧ FO.cnf.Satisfiable M :=
  Iff.rfl

/-! ### Successor-relay `SAT ≤_qfp ThreeSAT` gadget (`k = 5`) -/

section SatToThreeSAT

private inductive ThreeSATTag : Type
  | posStart
  | posStep
  | bridge
  | negStep
  | goal
  deriving DecidableEq

private def tagCode : ThreeSATTag → Fin 3 → Bool
  | .posStart => ![false, false, false]
  | .posStep => ![false, false, true]
  | .bridge => ![false, true, false]
  | .negStep => ![false, true, true]
  | .goal => ![true, false, false]

private theorem tagCode_injective : Function.Injective tagCode := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  cases a <;> cases b <;> simp_all [tagCode]

private def allThreeSATTags : List ThreeSATTag :=
  [.posStart, .posStep, .bridge, .negStep, .goal]

private abbrev pay0 : Fin (3 + 2) := Fin.natAdd 3 0
private abbrev pay1 : Fin (3 + 2) := Fin.natAdd 3 1

private noncomputable def isVarX (p1 : qfNumericLanguage.Formula (Fin 2 × Fin (3 + 2))) :
    qfNumericLanguage.Formula (Fin 2 × Fin (3 + 2)) :=
  hasBinaryTag 2 (tagCode .posStart) 1 ⊓ (QFNumeric.isZero (1, pay0) ⊓ p1)

private noncomputable def isRelay (t : ThreeSATTag)
    (p1 : qfNumericLanguage.Formula (Fin 2 × Fin (3 + 2))) :
    qfNumericLanguage.Formula (Fin 2 × Fin (3 + 2)) :=
  hasBinaryTag 2 (tagCode t) 1 ⊓ (QFNumeric.varEq (0, pay0) (1, pay0) ⊓ p1)

private noncomputable def tautHalf :
    ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin (3 + 2)) :=
  .guardAnd (isVarX (QFNumeric.isZero (1, pay1))) (.const true)

private noncomputable def posBranch : ThreeSATTag →
    ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin (3 + 2))
  | .posStart =>
    .branch (QFNumeric.isZero (0, pay1))
      (.guardAnd (isVarX (QFNumeric.isZero (1, pay1))) (.posLit FO.cnf.pos ![(0, pay0), (0, pay1)]))
      tautHalf
  | .posStep =>
    .branch (QFNumeric.isMax (0, pay1)).not
      (.branch (isRelay .posStep (QFNumeric.varEq (0, pay1) (1, pay1))) (.const true)
        (.guardAnd (isVarX (QFNumeric.varSucc (0, pay1) (1, pay1)))
          (.posLit FO.cnf.pos ![(0, pay0), (1, pay1)])))
      tautHalf
  | .bridge =>
    .branch (QFNumeric.isZero (0, pay1))
      (.guardAnd (isRelay .posStep (QFNumeric.isMax (1, pay1))) (.const true))
      tautHalf
  | .negStep =>
    .branch (QFNumeric.isMax (0, pay1)).not
      (.guardAnd (isRelay .bridge (QFNumeric.varEq (0, pay1) (1, pay1))) (.const true))
      tautHalf
  | .goal =>
    .branch (QFNumeric.isZero (0, pay1))
      (.guardAnd (isRelay .bridge (QFNumeric.isMax (1, pay1))) (.const true))
      tautHalf

private noncomputable def negBranch : ThreeSATTag →
    ProjectionFormula qfNumericLanguage FO.cnf (Fin 2 × Fin (3 + 2))
  | .posStart =>
    .branch (QFNumeric.isZero (0, pay1))
      (.guardAnd (isRelay .posStep (QFNumeric.isZero (1, pay1))) (.const true))
      tautHalf
  | .posStep =>
    .branch (QFNumeric.isMax (0, pay1)).not
      (.guardAnd (isRelay .posStep (QFNumeric.varSucc (0, pay1) (1, pay1))) (.const true))
      tautHalf
  | .bridge =>
    .branch (QFNumeric.isZero (0, pay1))
      (.branch (isRelay .bridge (QFNumeric.isZero (1, pay1))) (.const true)
        (.guardAnd (isVarX (QFNumeric.isZero (1, pay1)))
          (.posLit FO.cnf.neg ![(0, pay0), (0, pay1)])))
      tautHalf
  | .negStep =>
    .branch (QFNumeric.isMax (0, pay1)).not
      (.branch (isRelay .bridge (QFNumeric.varSucc (0, pay1) (1, pay1))) (.const true)
        (.guardAnd (isVarX (QFNumeric.varSucc (0, pay1) (1, pay1)))
          (.posLit FO.cnf.neg ![(0, pay0), (1, pay1)])))
      tautHalf
  | .goal =>
    .branch (QFNumeric.isZero (0, pay1))
      (.const false)
      tautHalf

/-- Quantifier-free projection formulas for the dimension-5 `SAT → ThreeSAT` successor-relay
construction. -/
noncomputable def satToThreeSATFormula :
    ∀ {r : ℕ}, FO.cnf.Relations r →
      ProjectionFormula qfNumericLanguage FO.cnf (Fin r × Fin 5)
  | _, .pos => dispatchBinaryTag (m := 2) 0 tagCode allThreeSATTags posBranch tautHalf
  | _, .neg => dispatchBinaryTag (m := 2) 0 tagCode allThreeSATTags negBranch tautHalf

/-- Dimension-5 full-tuple interpretation reducing `Ordered.SAT` to `Ordered.ThreeSAT` without
`BIT`. -/
noncomputable def satToThreeSATInterpretation : FullTupleInterpretation FO.cnf FO.cnf 5 :=
  FullTupleInterpretation.ofQFProjection satToThreeSATFormula

theorem isQFProjection_satToThreeSATInterpretation :
    satToThreeSATInterpretation.IsQFProjection := by
  refine FullTupleInterpretation.isQFProjection_ofQFProjection satToThreeSATFormula fun R => ?_
  cases R <;> refine isQF_dispatchBinaryTag (m := 2) 0 tagCode allThreeSATTags (fun t _ => ?_)
    (by fo_qf [tautHalf, isVarX])
  all_goals cases t <;> fo_qf [posBranch, negBranch, tautHalf, isVarX, isRelay]

/-! ### Tuple-level variable and clause semantics -/

private abbrev varX {n : ℕ} [Fact (2 ≤ n)] (x : Fin n) : Fin (3 + 2) → Fin n :=
  mkTagged (tagCode .posStart) ![0, x]

private abbrev varPos {n : ℕ} [Fact (2 ≤ n)] (c x : Fin n) : Fin (3 + 2) → Fin n :=
  mkTagged (tagCode .posStep) ![c, x]

private abbrev varNeg {n : ℕ} [Fact (2 ≤ n)] (c x : Fin n) : Fin (3 + 2) → Fin n :=
  mkTagged (tagCode .bridge) ![c, x]

private theorem eq_mkTagged_two {n : ℕ} [Fact (2 ≤ n)] {bs : Fin 3 → Bool}
    {v : Fin (3 + 2) → Fin n} {a b : Fin n} :
    (MatchBinaryTag bs v ∧ (v pay0 = a ∧ v pay1 = b)) ↔ v = mkTagged bs ![a, b] :=
  ⟨fun ⟨hm, h0, h1⟩ => by
    rw [eq_mkTagged_of_matchBinaryTag hm, mkTagged_inj]
    exact ⟨rfl, funext (Fin.cases h0 fun j => Subsingleton.elim j 0 ▸ h1)⟩,
   fun h => h ▸ ⟨(matchBinaryTag_mkTagged bs bs ![a, b]).mpr rfl,
     mkTagged_payload bs ![a, b] 0, mkTagged_payload bs ![a, b] 1⟩⟩

private theorem succ_fin_of_ne_max {n : ℕ} [Fact (2 ≤ n)] {x : Fin n}
    (hx : x ≠ QFNumeric.maxFin n) : x.val + 1 < n := by
  have hlt := x.isLt
  have hne : x.val ≠ n - 1 := fun hv => hx (Fin.ext hv)
  omega

private def nextFin {n : ℕ} [Fact (2 ≤ n)] (x : Fin n) (hx : x ≠ QFNumeric.maxFin n) : Fin n :=
  ⟨x.val + 1, succ_fin_of_ne_max hx⟩

private theorem val_eq_succ_iff_eq_nextFin {n : ℕ} [Fact (2 ≤ n)] {x y : Fin n}
    (hx : x ≠ QFNumeric.maxFin n) : x.val + 1 = y.val ↔ y = nextFin x hx :=
  ⟨fun h => Fin.ext h.symm, fun h => h ▸ rfl⟩

private theorem mem_allThreeSATTags (t : ThreeSATTag) : t ∈ allThreeSATTags := by
  cases t <;> simp [allThreeSATTags]

private theorem realize_tautHalf {n : ℕ} [Fact (2 ≤ n)] [FO.cnf.Structure (Fin n)]
    (u v : Fin (3 + 2) → Fin n) :
    tautHalf.toFormula.Realize (fun p : Fin 2 × Fin (3 + 2) => (![u, v] p.1) p.2) ↔ v = varX 0 := by
  fo_simp [tautHalf, isVarX, eq_mkTagged_two]

private theorem realize_isVarX_zero {n : ℕ} [Fact (2 ≤ n)] (u v : Fin (3 + 2) → Fin n) :
    (isVarX (QFNumeric.isZero (1, pay1))).Realize
        (fun p : Fin 2 × Fin (3 + 2) => (![u, v] p.1) p.2) ↔ v = varX 0 := by
  fo_simp [isVarX, eq_mkTagged_two]

private theorem realize_isVarX_succ {n : ℕ} [Fact (2 ≤ n)] {u v : Fin (3 + 2) → Fin n}
    (hx : u pay1 ≠ QFNumeric.maxFin n) :
    (isVarX (QFNumeric.varSucc (0, pay1) (1, pay1))).Realize
        (fun p : Fin 2 × Fin (3 + 2) => (![u, v] p.1) p.2) ↔
      v = varX (nextFin (u pay1) hx) := by
  fo_simp [isVarX, val_eq_succ_iff_eq_nextFin hx, eq_mkTagged_two]

private theorem realize_isRelay_zero {n : ℕ} [Fact (2 ≤ n)] (t : ThreeSATTag)
    (u v : Fin (3 + 2) → Fin n) :
    (isRelay t (QFNumeric.isZero (1, pay1))).Realize
        (fun p : Fin 2 × Fin (3 + 2) => (![u, v] p.1) p.2) ↔
      v = mkTagged (tagCode t) ![u pay0, 0] := by
  fo_simp [isRelay, eq_comm (a := u pay0), eq_mkTagged_two]

private theorem realize_isRelay_same {n : ℕ} [Fact (2 ≤ n)] (t : ThreeSATTag)
    (u v : Fin (3 + 2) → Fin n) :
    (isRelay t (QFNumeric.varEq (0, pay1) (1, pay1))).Realize
        (fun p : Fin 2 × Fin (3 + 2) => (![u, v] p.1) p.2) ↔
      v = mkTagged (tagCode t) ![u pay0, u pay1] := by
  fo_simp [isRelay, eq_comm (a := u pay0), eq_comm (a := u pay1), eq_mkTagged_two]

private theorem realize_isRelay_succ {n : ℕ} [Fact (2 ≤ n)] {t : ThreeSATTag}
    {u v : Fin (3 + 2) → Fin n} (hx : u pay1 ≠ QFNumeric.maxFin n) :
    (isRelay t (QFNumeric.varSucc (0, pay1) (1, pay1))).Realize
        (fun p : Fin 2 × Fin (3 + 2) => (![u, v] p.1) p.2) ↔
      v = mkTagged (tagCode t) ![u pay0, nextFin (u pay1) hx] := by
  fo_simp [isRelay, eq_comm (a := u pay0), val_eq_succ_iff_eq_nextFin hx, eq_mkTagged_two]

private theorem realize_isRelay_max {n : ℕ} [Fact (2 ≤ n)] (t : ThreeSATTag)
    (u v : Fin (3 + 2) → Fin n) :
    (isRelay t (QFNumeric.isMax (1, pay1))).Realize
        (fun p : Fin 2 × Fin (3 + 2) => (![u, v] p.1) p.2) ↔
      v = mkTagged (tagCode t) ![u pay0, QFNumeric.maxFin n] := by
  fo_simp [isRelay, eq_comm (a := u pay0), eq_mkTagged_two]

private theorem mkTagged_tagCode_ne {n : ℕ} [Fact (2 ≤ n)] {t₁ t₂ : ThreeSATTag} (ht : t₁ ≠ t₂)
    (p₁ p₂ : Fin 2 → Fin n) :
    mkTagged (tagCode t₁) p₁ ≠ mkTagged (tagCode t₂) p₂ :=
  fun h => ht (tagCode_injective (mkTagged_inj.mp h).1)

/-- The image's literal relation of polarity `b` dispatches on the clause tag to that polarity's
branch formulas, with `tautHalf` on untagged clauses. -/
private theorem relMap_lit (M : Structure FO.cnf) (b : Bool) (u v : Fin (3 + 2) → Fin M.size) :
    (satToThreeSATInterpretation.tupleStructure M).RelMap (FO.cnf.lit b) ![u, v] ↔
      (∃ t ∈ allThreeSATTags, MatchBinaryTag (tagCode t) u ∧
          ((if b then posBranch t else negBranch t)).toFormula.Realize
            (fun p : Fin 2 × Fin (3 + 2) => (![u, v] p.1) p.2)) ∨
        ((∀ t ∈ allThreeSATTags, ¬ MatchBinaryTag (tagCode t) u) ∧ v = varX 0) := by
  rw [← realize_tautHalf u v, satToThreeSATInterpretation,
    FullTupleInterpretation.relMap_tupleStructure_ofQFProjection]
  cases b
  · exact realize_dispatchBinaryTag 0 tagCode_injective allThreeSATTags negBranch tautHalf _
  · exact realize_dispatchBinaryTag 0 tagCode_injective allThreeSATTags posBranch tautHalf _

/-- On a tagged clause `u = mkTagged (tagCode t) p`, `dispatchBinaryTag 0` selects `branchFn t`. -/
private theorem relMap_on_tagged (M : Structure FO.cnf) (b : Bool) (t : ThreeSATTag)
    (u v : Fin (3 + 2) → Fin M.size) (hm : MatchBinaryTag (tagCode t) u) :
    (satToThreeSATInterpretation.tupleStructure M).RelMap (FO.cnf.lit b) ![u, v] ↔
      ((if b then posBranch t else negBranch t)).toFormula.Realize
        (fun p : Fin 2 × Fin (3 + 2) => (![u, v] p.1) p.2) := by
  rw [relMap_lit]
  constructor
  · rintro (⟨t', _, hm', hb⟩ | ⟨hall, -⟩)
    · have heq := tagCode_injective (matchBinaryTag_unique hm hm')
      subst heq
      exact hb
    · exact False.elim (hall t (mem_allThreeSATTags t) hm)
  · intro hb
    exact Or.inl ⟨t, mem_allThreeSATTags t, hm, hb⟩

/-- Payload-coordinate guard selecting the active clauses of each `ThreeSATTag`. -/
private def tagActive {n : ℕ} [Fact (2 ≤ n)] : ThreeSATTag → Fin n → Prop
  | .posStart | .bridge | .goal => fun x => x = 0
  | .posStep | .negStep => fun x => x ≠ QFNumeric.maxFin n

/-- Exact literal relation of an active tagged clause at payload `(c, x)`. -/
private def activeLit (M : Structure FO.cnf) (t : ThreeSATTag) (c x : Fin M.size)
    (hact : tagActive t x) (b : Bool) (v : Fin (3 + 2) → Fin M.size) : Prop :=
  match t, b with
  | .posStart, true => v = varX 0 ∧ RelMap (M := M) FO.cnf.pos ![c, 0]
  | .posStart, false => v = varPos c 0
  | .posStep, true =>
    v = varPos c x ∨
      (v = varX (nextFin x hact) ∧ RelMap (M := M) FO.cnf.pos ![c, nextFin x hact])
  | .posStep, false => v = varPos c (nextFin x hact)
  | .bridge, true => v = varPos c (QFNumeric.maxFin M.size)
  | .bridge, false => v = varNeg c 0 ∨ (v = varX 0 ∧ RelMap (M := M) FO.cnf.neg ![c, 0])
  | .negStep, true => v = varNeg c x
  | .negStep, false =>
    v = varNeg c (nextFin x hact) ∨
      (v = varX (nextFin x hact) ∧ RelMap (M := M) FO.cnf.neg ![c, nextFin x hact])
  | .goal, true => v = varNeg c (QFNumeric.maxFin M.size)
  | .goal, false => False

/-- Every untagged or inactive tagged tuple carries the 2-literal tautology `varX 0 ∨ ¬ varX 0`. -/
private theorem relMap_of_not_active (M : Structure FO.cnf) {u : Fin (3 + 2) → Fin M.size}
    (h : ¬ ∃ t, MatchBinaryTag (tagCode t) u ∧ tagActive t (u pay1)) (b : Bool)
    (v : Fin (3 + 2) → Fin M.size) :
    (satToThreeSATInterpretation.tupleStructure M).RelMap (FO.cnf.lit b) ![u, v] ↔ v = varX 0 := by
  by_cases htag : ∃ t, MatchBinaryTag (tagCode t) u
  · obtain ⟨t, hm⟩ := htag
    have hna : ¬ tagActive t (u pay1) := fun ha => h ⟨t, hm, ha⟩
    rw [relMap_on_tagged M b t u v hm]
    cases t <;>
    · simp only [tagActive, not_not] at hna
      cases b <;> fo_simp [posBranch, negBranch, hna, realize_tautHalf]
  · rw [relMap_lit]
    exact ⟨fun | .inl ⟨t, _, hm, _⟩ => (htag ⟨t, hm⟩).elim | .inr ⟨_, hv⟩ => hv,
      fun hv => .inr ⟨fun t _ hm => htag ⟨t, hm⟩, hv⟩⟩

/-- On an active tagged tuple `u` with payload `(c, x)`, the image's literal relation equals
`activeLit`. -/
private theorem relMap_of_active (M : Structure FO.cnf) {t : ThreeSATTag}
    {u : Fin (3 + 2) → Fin M.size} {c x : Fin M.size}
    (hm : MatchBinaryTag (tagCode t) u) (h0 : u pay0 = c) (h1 : u pay1 = x)
    (hact : tagActive t x) (b : Bool) (v : Fin (3 + 2) → Fin M.size) :
    (satToThreeSATInterpretation.tupleStructure M).RelMap (FO.cnf.lit b) ![u, v] ↔
      activeLit M t c x hact b v := by
  subst h0
  subst h1
  rw [relMap_on_tagged M b t u v hm]
  have hor {r : Fin (3 + 2) → Fin M.size} {y : Fin M.size} (P : Fin M.size → Prop)
      (hne : varX y ≠ r) :
      (v = r ∨ ¬ v = r ∧ v = varX y ∧ P (v pay1)) ↔ v = r ∨ v = varX y ∧ P y := by
    have hpay : (varX y) pay1 = y := mkTagged_payload _ _ 1
    exact or_congr_right
      ⟨fun ⟨_, hv, hP⟩ => ⟨hv, hpay ▸ hv ▸ hP⟩,
       fun ⟨hv, hP⟩ => ⟨hv ▸ hne, hv, hv.symm ▸ hpay.symm ▸ hP⟩⟩
  cases t <;> dsimp only [tagActive] at hact <;> cases b
  · fo_simp [activeLit, negBranch, hact, realize_isRelay_zero]
  · fo_simp [activeLit, posBranch, hact, realize_isVarX_zero]
  · fo_simp [activeLit, negBranch, hact, realize_isRelay_succ hact]
  · fo_simp [activeLit, posBranch, hact, realize_isRelay_same, realize_isVarX_succ hact]
    exact hor (fun z => RelMap (M := M) FO.cnf.pos ![u pay0, z])
      (mkTagged_tagCode_ne (by decide) _ _)
  · fo_simp [activeLit, negBranch, hact, realize_isRelay_zero, realize_isVarX_zero]
    exact hor (fun _ => RelMap (M := M) FO.cnf.neg ![u pay0, 0])
      (mkTagged_tagCode_ne (by decide) _ _)
  · fo_simp [activeLit, posBranch, hact, realize_isRelay_max]
  · fo_simp [activeLit, negBranch, hact, realize_isRelay_succ hact, realize_isVarX_succ hact]
    exact hor (fun z => RelMap (M := M) FO.cnf.neg ![u pay0, z])
      (mkTagged_tagCode_ne (by decide) _ _)
  · fo_simp [activeLit, posBranch, hact, realize_isRelay_same]
  · fo_simp [activeLit, negBranch, hact]
  · fo_simp [activeLit, posBranch, hact, realize_isRelay_max]

private theorem isThreeCNF_tupleStructure (M : Structure FO.cnf) :
    letI := satToThreeSATInterpretation.tupleStructure M
    FO.cnf.IsThreeCNF (Fin (3 + 2) → Fin M.size) := by
  let _ := satToThreeSATInterpretation.tupleStructure M
  intro u
  by_cases hact : ∃ t, MatchBinaryTag (tagCode t) u ∧ tagActive t (u pay1)
  · obtain ⟨t, hm, hact⟩ := hact
    have hsub (l₁ l₂ l₃ : Bool × (Fin (3 + 2) → Fin M.size))
        (h : ∀ b v, activeLit M t (u pay0) (u pay1) hact b v → (b, v) ∈ ({l₁, l₂, l₃} : Set _)) :
        (FO.cnf.literals u).encard ≤ 3 :=
      Set.encard_le_three_of_subset l₁ l₂ l₃ fun ⟨b, v⟩ hbv =>
        h b v ((relMap_of_active M hm rfl rfl hact b v).mp hbv)
    have h12 {a b₁ b₂ : Fin (3 + 2) → Fin M.size} {P : Prop}
        (ht : ∀ v, activeLit M t (u pay0) (u pay1) hact true v → v = a)
        (hf : ∀ v, activeLit M t (u pay0) (u pay1) hact false v → v = b₁ ∨ v = b₂ ∧ P) :
        (FO.cnf.literals u).encard ≤ 3 :=
      hsub (true, a) (false, b₁) (false, b₂) fun
        | true, v, h => (ht v h) ▸ .inl rfl
        | false, v, h => (hf v h).elim (fun hv => hv ▸ .inr (.inl rfl))
            (fun ⟨hv, _⟩ => hv ▸ .inr (.inr rfl))
    cases t
    · exact hsub (true, varX 0) (false, varPos (u pay0) 0) (false, varPos (u pay0) 0)
        fun | true, _, ⟨rfl, _⟩ => .inl rfl | false, _, rfl => .inr (.inl rfl)
    · exact hsub (true, varPos (u pay0) (u pay1)) (true, varX (nextFin (u pay1) hact))
        (false, varPos (u pay0) (nextFin (u pay1) hact)) fun
        | true, _, .inl rfl => .inl rfl
        | true, _, .inr ⟨rfl, _⟩ => .inr (.inl rfl)
        | false, _, rfl => .inr (.inr rfl)
    · exact h12 (fun _ => id) (fun _ => id)
    · exact h12 (fun _ => id) (fun _ => id)
    · exact hsub (true, varNeg (u pay0) (QFNumeric.maxFin M.size))
        (true, varNeg (u pay0) (QFNumeric.maxFin M.size))
        (true, varNeg (u pay0) (QFNumeric.maxFin M.size)) fun | true, _, rfl => .inl rfl
  · exact Set.encard_le_three_of_subset (true, varX 0) (false, varX 0) (false, varX 0)
      fun ⟨b, v⟩ hbv => by
        have hv := (relMap_of_not_active M hact b v).mp hbv
        cases b <;> simp [hv]

private theorem satisfiable_satToThreeSAT_of_satisfiable (M : Structure FO.cnf)
    (hM : FO.cnf.Satisfiable M) :
    letI := satToThreeSATInterpretation.tupleStructure M
    FO.cnf.Satisfiable (Fin (3 + 2) → Fin M.size) := by
  let _ := satToThreeSATInterpretation.tupleStructure M
  obtain ⟨A, hA⟩ := hM
  let PosUpTo (c x : Fin M.size) : Prop :=
    ∃ y : Fin M.size, y ≤ x ∧ RelMap (M := M) FO.cnf.pos ![c, y] ∧ A y
  let NegUpTo (c x : Fin M.size) : Prop :=
    (∃ y : Fin M.size, RelMap (M := M) FO.cnf.pos ![c, y] ∧ A y) ∨
      ∃ y : Fin M.size, y ≤ x ∧ RelMap (M := M) FO.cnf.neg ![c, y] ∧ ¬ A y
  let B (v : Fin (3 + 2) → Fin M.size) : Prop :=
    (MatchBinaryTag (tagCode .posStart) v ∧ v pay0 = 0 ∧ A (v pay1)) ∨
      (MatchBinaryTag (tagCode .posStep) v ∧ PosUpTo (v pay0) (v pay1)) ∨
      (MatchBinaryTag (tagCode .bridge) v ∧ NegUpTo (v pay0) (v pay1))
  have hB_varX (x : Fin M.size) : B (varX x) ↔ A x := by
    simp [B, tagCode_injective.eq_iff]
  have hB_varPos (c x : Fin M.size) : B (varPos c x) ↔ PosUpTo c x := by
    simp [B, tagCode_injective.eq_iff]
  have hB_varNeg (c x : Fin M.size) : B (varNeg c x) ↔ NegUpTo c x := by
    simp [B, tagCode_injective.eq_iff]
  refine ⟨B, fun u => ?_⟩
  by_cases hact : ∃ t, MatchBinaryTag (tagCode t) u ∧ tagActive t (u pay1)
  · obtain ⟨t, hm, hact⟩ := hact
    have hPos {v} (hl : activeLit M t (u pay0) (u pay1) hact true v) (hv : B v) :
        FO.cnf.ClauseSatisfied B u :=
      ⟨v, .inl ⟨(relMap_of_active M hm rfl rfl hact true v).mpr hl, hv⟩⟩
    have hNeg {v} (hl : activeLit M t (u pay0) (u pay1) hact false v) (hv : ¬ B v) :
        FO.cnf.ClauseSatisfied B u :=
      ⟨v, .inr ⟨(relMap_of_active M hm rfl rfl hact false v).mpr hl, hv⟩⟩
    cases t
    · by_cases hp0 : B (varPos (u pay0) 0)
      · obtain ⟨y, hy0, hpos, hAy⟩ := (hB_varPos (u pay0) 0).mp hp0
        obtain rfl : y = 0 := Fin.ext (Nat.eq_zero_of_le_zero hy0)
        exact hPos ⟨rfl, hpos⟩ ((hB_varX 0).mpr hAy)
      · exact hNeg rfl hp0
    · let x' := nextFin (u pay1) hact
      by_cases hnext : B (varPos (u pay0) x')
      · obtain ⟨y, hy_le, hpos, hAy⟩ := (hB_varPos (u pay0) x').mp hnext
        by_cases hyle : y ≤ u pay1
        · exact hPos (.inl rfl) ((hB_varPos (u pay0) (u pay1)).mpr ⟨y, hyle, hpos, hAy⟩)
        · obtain rfl : y = x' := Fin.ext (Nat.le_antisymm hy_le (Nat.not_le.mp hyle))
          exact hPos (.inr ⟨rfl, hpos⟩) ((hB_varX x').mpr hAy)
      · exact hNeg rfl hnext
    · by_cases hn0 : B (varNeg (u pay0) 0)
      · rcases (hB_varNeg (u pay0) 0).mp hn0 with ⟨y, hpos, hAy⟩ | ⟨y, hy0, hneg, hnAy⟩
        · exact hPos rfl ((hB_varPos _ _).mpr ⟨y, Nat.le_sub_one_of_lt y.isLt, hpos, hAy⟩)
        · obtain rfl : y = 0 := Fin.ext (Nat.eq_zero_of_le_zero hy0)
          exact hNeg (.inr ⟨rfl, hneg⟩) (mt (hB_varX 0).mp hnAy)
      · exact hNeg (.inl rfl) hn0
    · let x' := nextFin (u pay1) hact
      by_cases hnext : B (varNeg (u pay0) x')
      · rcases (hB_varNeg (u pay0) x').mp hnext with ⟨y, hpos, hAy⟩ | ⟨y, hy_le, hneg, hnAy⟩
        · exact hPos rfl ((hB_varNeg _ _).mpr (.inl ⟨y, hpos, hAy⟩))
        · by_cases hyle : y ≤ u pay1
          · exact hPos rfl ((hB_varNeg _ _).mpr (.inr ⟨y, hyle, hneg, hnAy⟩))
          · obtain rfl : y = x' := Fin.ext (Nat.le_antisymm hy_le (Nat.not_le.mp hyle))
            exact hNeg (.inr ⟨rfl, hneg⟩) (mt (hB_varX x').mp hnAy)
      · exact hNeg (.inl rfl) hnext
    · obtain ⟨y, ⟨hpos, hAy⟩ | ⟨hneg, hnAy⟩⟩ := hA (u pay0)
      · exact hPos rfl ((hB_varNeg _ _).mpr (.inl ⟨y, hpos, hAy⟩))
      · exact hPos rfl ((hB_varNeg _ _).mpr (.inr ⟨y, Nat.le_sub_one_of_lt y.isLt, hneg, hnAy⟩))
  · by_cases hB : B (varX 0)
    · exact ⟨varX 0, .inl ⟨(relMap_of_not_active M hact true (varX 0)).mpr rfl, hB⟩⟩
    · exact ⟨varX 0, .inr ⟨(relMap_of_not_active M hact false (varX 0)).mpr rfl, hB⟩⟩

/-- A satisfying assignment of the image satisfies some literal of an active tagged clause at
payload `(c, x)`, read through `activeLit`. -/
private theorem exists_activeLit_of_satisfies (M : Structure FO.cnf)
    {B : (Fin (3 + 2) → Fin M.size) → Prop}
    (hB : letI := satToThreeSATInterpretation.tupleStructure M; FO.cnf.Satisfies B)
    (t : ThreeSATTag) (c x : Fin M.size) (hact : tagActive t x) :
    ∃ v, (activeLit M t c x hact true v ∧ B v) ∨
      (activeLit M t c x hact false v ∧ ¬ B v) := by
  let _ := satToThreeSATInterpretation.tupleStructure M
  let u := mkTagged (tagCode t) ![c, x]
  have hm : MatchBinaryTag (tagCode t) u := (matchBinaryTag_mkTagged _ _ _).mpr rfl
  have h0 : u pay0 = c := mkTagged_payload _ ![c, x] 0
  have h1 : u pay1 = x := mkTagged_payload _ ![c, x] 1
  obtain ⟨v, ⟨hp, hBv⟩ | ⟨hn, hnBv⟩⟩ := hB u
  · exact ⟨v, .inl ⟨(relMap_of_active M hm h0 h1 hact true v).mp hp, hBv⟩⟩
  · exact ⟨v, .inr ⟨(relMap_of_active M hm h0 h1 hact false v).mp hn, hnBv⟩⟩

private theorem satisfiable_of_satisfiable_satToThreeSAT (M : Structure FO.cnf)
    (h : letI := satToThreeSATInterpretation.tupleStructure M;
      FO.cnf.Satisfiable (Fin (3 + 2) → Fin M.size)) :
    FO.cnf.Satisfiable M := by
  let _ := satToThreeSATInterpretation.tupleStructure M
  obtain ⟨B, hB⟩ := h
  let A (x : Fin M.size) : Prop := B (varX x)
  refine ⟨A, fun c => ?_⟩
  have hpos_chain : ∀ k : ℕ, (hk : k < M.size) → B (varPos c ⟨k, hk⟩) →
      FO.cnf.ClauseSatisfied A c := by
    intro k
    induction k with
    | zero =>
      intro _ hBp
      obtain ⟨v, ⟨⟨rfl, hrel⟩, hBv⟩ | ⟨rfl, hnBv⟩⟩ :=
        exists_activeLit_of_satisfies M hB .posStart c 0 rfl
      · exact ⟨0, .inl ⟨hrel, hBv⟩⟩
      · exact False.elim (hnBv hBp)
    | succ k ih =>
      intro hk hBp
      have hmax : (⟨k, by omega⟩ : Fin M.size) ≠ QFNumeric.maxFin M.size :=
        Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_sub_of_add_lt hk))
      obtain ⟨v, ⟨rfl | ⟨rfl, hrel⟩, hBv⟩ | ⟨rfl, hnBv⟩⟩ :=
        exists_activeLit_of_satisfies M hB .posStep c ⟨k, by omega⟩ hmax
      · exact ih (by omega) hBv
      · exact ⟨⟨k + 1, hk⟩, .inl ⟨hrel, hBv⟩⟩
      · exact False.elim (hnBv hBp)
  have hneg_chain : ∀ k : ℕ, (hk : k < M.size) → B (varNeg c ⟨k, hk⟩) →
      FO.cnf.ClauseSatisfied A c := by
    intro k
    induction k with
    | zero =>
      intro _ hBn
      obtain ⟨v, ⟨rfl, hBv⟩ | ⟨rfl | ⟨rfl, hrel⟩, hnBv⟩⟩ :=
        exists_activeLit_of_satisfies M hB .bridge c 0 rfl
      · exact hpos_chain (M.size - 1) (NumericFunction.index_lt M.size_ge_two .max) hBv
      · exact False.elim (hnBv hBn)
      · exact ⟨0, .inr ⟨hrel, hnBv⟩⟩
    | succ k ih =>
      intro hk hBn
      have hmax : (⟨k, by omega⟩ : Fin M.size) ≠ QFNumeric.maxFin M.size :=
        Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_sub_of_add_lt hk))
      obtain ⟨v, ⟨rfl, hBv⟩ | ⟨rfl | ⟨rfl, hrel⟩, hnBv⟩⟩ :=
        exists_activeLit_of_satisfies M hB .negStep c ⟨k, by omega⟩ hmax
      · exact ih (by omega) hBv
      · exact False.elim (hnBv hBn)
      · exact ⟨⟨k + 1, hk⟩, .inr ⟨hrel, hnBv⟩⟩
  obtain ⟨v, ⟨rfl, hBv⟩ | ⟨hfalse, -⟩⟩ :=
    exists_activeLit_of_satisfies M hB .goal c 0 rfl
  · exact hneg_chain (M.size - 1) (NumericFunction.index_lt M.size_ge_two .max) hBv
  · exact hfalse.elim

end SatToThreeSAT

/-- **Every clause of the `satToThreeSATInterpretation` image has at most three literals** on every
input structure `M`. -/
theorem isThreeCNF_satToThreeSAT
    {hI : satToThreeSATInterpretation.toDomainInterpretation.Admissible}
    (M : Structure FO.cnf) :
    FO.cnf.IsThreeCNF (satToThreeSATInterpretation.toDomainInterpretation.map hI M) := by
  let _ := satToThreeSATInterpretation.tupleStructure M
  exact (FO.cnf.isThreeCNF_iff_of_equiv
    (satToThreeSATInterpretation.tupleEquiv (by decide) M)).mp (isThreeCNF_tupleStructure M)

/-- **Exact `ThreeSAT` preservation of `satToThreeSATInterpretation`**: on every ordered `FO.cnf`
structure `M`, the dimension-5 image belongs to `Ordered.ThreeSAT` if and only if `M ∈ Ordered.SAT`.
-/
theorem mem_ThreeSAT_satToThreeSATInterpretation
    {hI : satToThreeSATInterpretation.toDomainInterpretation.Admissible}
    (M : Structure FO.cnf) :
    satToThreeSATInterpretation.toDomainInterpretation.map hI M ∈ ThreeSAT ↔ M ∈ SAT := by
  have hiso := satToThreeSATInterpretation.mem_of_isoClosed FO.cnf.isoClosed_ThreeSAT
    (by decide) (hI := hI) M
  change satToThreeSATInterpretation.toDomainInterpretation.map hI M ∈
    {N : Structure FO.cnf | Bundled.of (c := FO.cnf.Structure) N ∈ FO.cnf.ThreeSAT} ↔ _
  rw [← hiso, mem_SAT]
  let _ := satToThreeSATInterpretation.tupleStructure M
  change (FO.cnf.IsThreeCNF (Fin (3 + 2) → Fin M.size) ∧
    FO.cnf.Satisfiable (Fin (3 + 2) → Fin M.size)) ↔ FO.cnf.Satisfiable M
  exact ⟨fun ⟨_, h⟩ => satisfiable_of_satisfiable_satToThreeSAT M h,
    fun h => ⟨isThreeCNF_tupleStructure M, satisfiable_satToThreeSAT_of_satisfiable M h⟩⟩

/-- **`Ordered.SAT` quantifier-free projection reduces to `Ordered.ThreeSAT`** (without `BIT`). -/
theorem sat_qfProjectionReduces_ThreeSAT : QFProjectionReduces SAT ThreeSAT :=
  QFProjectionReduces.of_qfProjection isQFProjection_satToThreeSATInterpretation (by decide)
    fun M => (mem_ThreeSAT_satToThreeSATInterpretation M).symm

end Cslib.Logic.FO.Ordered
