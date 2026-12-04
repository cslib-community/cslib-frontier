/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Locality.Hanf
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.NatCard
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Tactic.FinCases

/-!
# Locality ranks and the bounded number of degrees property (BNDP)

This module develops Sections 4.3 and 4.4 of [Libkin][Libkin2004]:

* **Hanf-locality and Gaifman-locality ranks** ([Libkin, Definitions 4.6 and 4.7,
  Theorem 4.11][Libkin2004]): `IsHanfLocalAt`, `IsHanfLocal`, `hanfRank`, `IsGaifmanLocalAt`,
  `IsGaifmanLocal`, and `gaifmanRank` formalize `k`-ary query locality and locality ranks on
  finite structures. `IsHanfLocalAt.isGaifmanLocalAt` and `gaifmanRank_le_of_isHanfLocal` prove
  Theorem 4.11: every Hanf-local query is Gaifman-local with `lr(Q) ≤ 3 · hlr(Q) + 1`.
* **Degree sets and bounded-degree structures** ([Libkin, Definition 4.14 and
  Lemma 4.15][Libkin2004]): `relDeg`, `degreeSet`, `structDegreeSet`, `HasBoundedRelDegree`, and
  `HasBoundedGaifmanDegree` formalize relation-position degrees and bounded-degree classes
  `STRUCT_l[σ]`. Over vocabularies with finitely many relation symbols, uniform relation-degree
  bounds and uniform Gaifman-graph-degree bounds are equivalent
  (`exists_hasBoundedGaifmanDegree_of_relDegree`, `exists_hasBoundedRelDegree_of_gaifmanDegree`).
* **Extending neighborhood isomorphism to tuple bijections** ([Libkin, Claim 4.18][Libkin2004]):
  `NbhdIso.exists_tupleEquiv` lifts a single-point neighborhood isomorphism at radius
  `iterHanfRadius d (k - 1)` to a bijection between `k`-tuples fixing coordinate `i` that
  preserves radius-`d` neighborhood isomorphism of the full `k`-tuples.
* **The bounded number of degrees property (BNDP)** ([Libkin, Definition 4.16, Theorem 4.17, and
  Corollary 4.19][Libkin2004]): `HasBNDP` asserts that, on each bounded-degree class
  `STRUCT_l[σ]`, the cardinality of the query's output degree set is uniformly bounded. Every
  Gaifman-local query (`IsGaifmanLocalAt.hasBNDP`, `IsGaifmanLocal.hasBNDP`), and in particular
  every first-order formula over a finite relational language (`Formula.hasBNDP`), has the BNDP.

**Scope and conventions.** Following `CslibFrontier.Logics.FirstOrder.Locality.Hanf`, Hanf-locality
(`IsHanfLocalAt`) quantifies over finite nonempty structures (`[Finite M] [Nonempty M]`) to avoid
nullary-relation counterexamples on empty carriers; Gaifman-locality (`IsGaifmanLocalAt`) and
`HasBNDP` require only `[Finite M]`. For `Claim 4.18`, fixing coordinate `i` and extending by
`k - 1` additional coordinates via iterated `HanfEquiv` produces a fibered bijection on the
remaining `k - 1` coordinates (equivalently on `{t : Fin k → M // t i = x}`), rather than a
single carrier bijection independent of the earlier coordinates; this yields exact equality of
output degrees `relDeg (Q M) i x = relDeg (Q M) i y` for Theorem 4.17.

## Main definitions

* `Cslib.Logic.FO.Locality.IsHanfLocalAt`, `Cslib.Logic.FO.Locality.IsHanfLocal`,
  `Cslib.Logic.FO.Locality.hanfRank`: Hanf-locality and Hanf-locality rank
  ([Libkin, Definition 4.6][Libkin2004]).
* `Cslib.Logic.FO.Locality.IsGaifmanLocalAt`, `Cslib.Logic.FO.Locality.IsGaifmanLocal`,
  `Cslib.Logic.FO.Locality.gaifmanRank`: Gaifman-locality and Gaifman-locality rank
  ([Libkin, Definition 4.7][Libkin2004]).
* `Cslib.Logic.FO.Locality.relDeg`, `Cslib.Logic.FO.Locality.degreeSet`,
  `Cslib.Logic.FO.Locality.structDegreeSet`, `Cslib.Logic.FO.Locality.HasBoundedRelDegree`,
  `Cslib.Logic.FO.Locality.HasBoundedGaifmanDegree`: degree sets and bounded-degree structures
  ([Libkin, Definition 4.14][Libkin2004]).
* `Cslib.Logic.FO.Locality.HasBNDP`: bounded number of degrees property
  ([Libkin, Definition 4.16][Libkin2004]).
* `Cslib.Logic.FO.Locality.iterHanfRadius`: radius recursion `d ↦ 3d + 1` used in Claim 4.18.

## Main results

* `Cslib.Logic.FO.Locality.IsHanfLocalAt.isGaifmanLocalAt`,
  `Cslib.Logic.FO.Locality.gaifmanRank_le_of_isHanfLocal`: Hanf-local implies Gaifman-local with
  `lr(Q) ≤ 3 · hlr(Q) + 1` ([Libkin, Theorem 4.11][Libkin2004]).
* `Cslib.Logic.FO.Locality.exists_hasBoundedGaifmanDegree_of_relDegree`,
  `Cslib.Logic.FO.Locality.exists_hasBoundedRelDegree_of_gaifmanDegree`: equivalence of
  relation-degree and Gaifman-graph-degree bounds ([Libkin, Lemma 4.15][Libkin2004]).
* `Cslib.Logic.FO.Locality.NbhdIso.exists_tupleEquiv`: extending single-point neighborhood
  isomorphism to a neighborhood-isomorphism-preserving bijection on `k`-tuples
  ([Libkin, Claim 4.18][Libkin2004]).
* `Cslib.Logic.FO.Locality.IsGaifmanLocalAt.hasBNDP`,
  `Cslib.Logic.FO.Locality.IsGaifmanLocal.hasBNDP`: every Gaifman-local query has the BNDP
  ([Libkin, Theorem 4.17][Libkin2004]).
* `Cslib.Logic.FO.Locality.Formula.hasBNDP`: every first-order query over a finite relational
  language has the BNDP ([Libkin, Corollary 4.19][Libkin2004]).

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Chapter 4: Definitions 4.6 and 4.7
  (pp. 47–48), Theorem 4.11 (p. 51), Definitions 4.14 and 4.16 (p. 55), Lemma 4.15 (p. 55),
  Theorem 4.17 and Claim 4.18 (p. 56), and Corollary 4.19 (p. 57).
-/

public section

open FirstOrder Language Structure

namespace Cslib.Logic.FO.Locality

universe u v w

variable {L : Language.{u, v}}

/-! ### Hanf-locality and Gaifman-locality ranks -/

section LocalityRank

/-- A `k`-ary query `Q` is **Hanf-local at radius `d`** ([Libkin, Definition 4.6][Libkin2004])
when Hanf-equivalent tuples across finite nonempty `L`-structures agree on `Q`. -/
@[expose] def IsHanfLocalAt (L : Language.{u, v}) {k : ℕ} (d : ℕ)
    (Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) : Prop :=
  ∀ (M N : Type w) [L.Structure M] [L.Structure N] [Finite M] [Nonempty M]
    (a : Fin k → M) (b : Fin k → N), HanfEquiv L d a b → (Q M a ↔ Q N b)

/-- A `k`-ary query `Q` is **Hanf-local** ([Libkin, Definition 4.6][Libkin2004]) if it is
Hanf-local at some radius `d`. -/
@[expose] def IsHanfLocal (L : Language.{u, v}) {k : ℕ}
    (Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) : Prop :=
  ∃ d, IsHanfLocalAt L d Q

/-- The **Hanf-locality rank** `hlr(Q)` of a Hanf-local query
([Libkin, Definition 4.6][Libkin2004]): the least radius `d` witnessing `IsHanfLocalAt L d Q`. -/
noncomputable def hanfRank (L : Language.{u, v}) {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsHanfLocal L Q) : ℕ :=
  letI := Classical.propDecidable
  Nat.find h

theorem isHanfLocalAt_hanfRank {k : ℕ} {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (h : IsHanfLocal L Q) : IsHanfLocalAt L (hanfRank L h) Q :=
  letI := Classical.propDecidable
  Nat.find_spec h

theorem hanfRank_le {k d : ℕ} {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (h : IsHanfLocal L Q) (hd : IsHanfLocalAt L d Q) : hanfRank L h ≤ d :=
  letI := Classical.propDecidable
  Nat.find_min' h hd

theorem IsHanfLocalAt.mono {k d r : ℕ} {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (h : IsHanfLocalAt L d Q) (hdr : d ≤ r) : IsHanfLocalAt L r Q :=
  fun M N _ _ _ _ a b hab => h M N a b (hab.mono hdr)

/-- Every first-order formula over a relational language is Hanf-local at radius
`(3 ^ quantifierRank φ - 1) / 2` ([Libkin, Theorem 4.12][Libkin2004]). -/
theorem isHanfLocalAt_formula [L.IsRelational] {k : ℕ} (φ : L.Formula (Fin k)) :
    IsHanfLocalAt L ((3 ^ quantifierRank φ - 1) / 2)
      (fun (M : Type w) [L.Structure M] a => φ.Realize a) :=
  fun _ _ _ _ _ _ _ _ hab => hab.duplicatorWins.formula_realize_iff le_rfl

/-- A `k`-ary query `Q` is **Gaifman-local at radius `d`** ([Libkin, Definition 4.7][Libkin2004])
when tuples with isomorphic radius-`d` neighborhoods inside any finite `L`-structure agree on
`Q`. -/
@[expose] def IsGaifmanLocalAt (L : Language.{u, v}) {k : ℕ} (d : ℕ)
    (Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) : Prop :=
  ∀ (M : Type w) [L.Structure M] [Finite M] (a₁ a₂ : Fin k → M),
    NbhdIso L d a₁ a₂ → (Q M a₁ ↔ Q M a₂)

/-- A `k`-ary query `Q` is **Gaifman-local** ([Libkin, Definition 4.7][Libkin2004]) if it is
Gaifman-local at some radius `d`. -/
@[expose] def IsGaifmanLocal (L : Language.{u, v}) {k : ℕ}
    (Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) : Prop :=
  ∃ d, IsGaifmanLocalAt L d Q

/-- The **Gaifman-locality rank** `lr(Q)` of a Gaifman-local query
([Libkin, Definition 4.7][Libkin2004]): the least radius `d` witnessing
`IsGaifmanLocalAt L d Q`. -/
noncomputable def gaifmanRank (L : Language.{u, v}) {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsGaifmanLocal L Q) : ℕ :=
  letI := Classical.propDecidable
  Nat.find h

theorem isGaifmanLocalAt_gaifmanRank {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsGaifmanLocal L Q) :
    IsGaifmanLocalAt L (gaifmanRank L h) Q :=
  letI := Classical.propDecidable
  Nat.find_spec h

theorem gaifmanRank_le {k d : ℕ} {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (h : IsGaifmanLocal L Q) (hd : IsGaifmanLocalAt L d Q) : gaifmanRank L h ≤ d :=
  letI := Classical.propDecidable
  Nat.find_min' h hd

theorem IsGaifmanLocalAt.mono {k d r : ℕ} {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop}
    (h : IsGaifmanLocalAt L d Q) (hdr : d ≤ r) : IsGaifmanLocalAt L r Q :=
  fun M _ _ a₁ a₂ hab => h M a₁ a₂ (hab.mono hdr)

/-- Every first-order formula over a relational language is Gaifman-local at radius
`(3 ^ (quantifierRank φ + 1) - 1) / 2` ([Libkin, Corollary 4.13][Libkin2004]). -/
theorem isGaifmanLocalAt_formula [L.IsRelational] {k : ℕ} (φ : L.Formula (Fin k)) :
    IsGaifmanLocalAt L ((3 ^ (quantifierRank φ + 1) - 1) / 2)
      (fun (M : Type w) [L.Structure M] a => φ.Realize a) :=
  fun _ _ _ _ _ hab => hab.formula_realize_iff le_rfl

/-- [Libkin, Theorem 4.11][Libkin2004]: a query that is Hanf-local at radius `d` is Gaifman-local
at radius `3 * d + 1`. -/
theorem IsHanfLocalAt.isGaifmanLocalAt {k d : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsHanfLocalAt L d Q) :
    IsGaifmanLocalAt L (3 * d + 1) Q := by
  intro M _ _ a₁ a₂ hab
  rcases isEmpty_or_nonempty M with _ | _
  · obtain _ | k' := k
    · rw [Subsingleton.elim a₁ a₂]
    · exact isEmptyElim (a₁ 0)
  · exact h M M a₁ a₂ (hanfEquiv_of_nbhdIso (Equiv.refl M) (fun _ => NbhdIso.refl _ _) hab)

/-- Every Hanf-local query is Gaifman-local ([Libkin, Theorem 4.11][Libkin2004]). -/
theorem IsHanfLocal.isGaifmanLocal {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsHanfLocal L Q) :
    IsGaifmanLocal L Q :=
  let ⟨d, hd⟩ := h; ⟨3 * d + 1, hd.isGaifmanLocalAt⟩

/-- **Locality rank inequality** ([Libkin, Theorem 4.11][Libkin2004]): `lr(Q) ≤ 3 · hlr(Q) + 1`. -/
theorem gaifmanRank_le_of_isHanfLocal {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (h : IsHanfLocal L Q) :
    gaifmanRank L h.isGaifmanLocal ≤ 3 * hanfRank L h + 1 :=
  gaifmanRank_le h.isGaifmanLocal (isHanfLocalAt_hanfRank h).isGaifmanLocalAt

end LocalityRank

/-! ### Degree sets and bounded-degree structures -/

section DegreeSet

/-- The position-`i` degree of `a` in a `l`-ary relation `S`: the number of tuples `t` in `S`
having `t i = a` ([Libkin, Definition 4.14][Libkin2004]). -/
@[expose] noncomputable def relDeg {M : Type*} {l : ℕ} (S : (Fin l → M) → Prop) (i : Fin l)
    (a : M) : ℕ :=
  Nat.card {t : Fin l → M // S t ∧ t i = a}

/-- The **degree set** of a `l`-ary relation `S` on `M` ([Libkin, Definition 4.14][Libkin2004]):
all position degrees `relDeg S i a` achieved by elements of `M`. -/
@[expose] noncomputable def degreeSet {M : Type*} {l : ℕ} (S : (Fin l → M) → Prop) : Set ℕ :=
  {d | ∃ (i : Fin l) (a : M), relDeg S i a = d}

/-- The **degree set** of an `L`-structure `M` ([Libkin, Definition 4.14][Libkin2004]): the union
of the degree sets of all relations in `L`. -/
@[expose] noncomputable def structDegreeSet (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Set ℕ :=
  {d | ∃ (l : ℕ) (R : L.Relations l), d ∈ degreeSet (M := M) (RelMap R)}

/-- `M ∈ STRUCT_l[σ]` ([Libkin, Definition 4.14][Libkin2004]): every relation-position degree of `M`
is at most `l`. -/
@[expose] def HasBoundedRelDegree (L : Language.{u, v}) (l : ℕ) (M : Type w) [L.Structure M] :
    Prop :=
  ∀ d ∈ structDegreeSet L M, d ≤ l

/-- Every element of `M` has degree at most `l` in the Gaifman graph `gaifmanGraph L M`. -/
@[expose] def HasBoundedGaifmanDegree (L : Language.{u, v}) (l : ℕ) (M : Type w)
    [L.Structure M] : Prop :=
  ∀ x : M, Nat.card ((gaifmanGraph L M).neighborSet x) ≤ l

private abbrev WitnessIndex (L : Language.{u, v}) : Type v :=
  Σ (p : Σ m : ℕ, L.Relations m), {q : Fin p.1 × Fin p.1 // q.1 ≠ q.2}

private noncomputable def maxRelArity (L : Language.{u, v}) [Finite (Σ m, L.Relations m)] : ℕ :=
  letI := Fintype.ofFinite (Σ m : ℕ, L.Relations m)
  (Finset.univ : Finset (Σ m : ℕ, L.Relations m)).sup Sigma.fst

private theorem le_maxRelArity [Finite (Σ m, L.Relations m)] {m : ℕ}
    (R : L.Relations m) : m ≤ maxRelArity L :=
  letI := Fintype.ofFinite (Σ k : ℕ, L.Relations k)
  Finset.le_sup (f := Sigma.fst)
    (Finset.mem_univ (⟨m, R⟩ : Σ k : ℕ, L.Relations k))

/-- Uniform relation-degree bounds imply uniform Gaifman-graph-degree bounds over a language with
finitely many relation symbols ([Libkin, Lemma 4.15][Libkin2004]). -/
theorem exists_hasBoundedGaifmanDegree_of_relDegree [Finite (Σ m, L.Relations m)] (l : ℕ) :
    ∃ B : ℕ, ∀ (M : Type w) [L.Structure M] [Finite M],
      HasBoundedRelDegree L l M → HasBoundedGaifmanDegree L B M := by
  classical
  refine ⟨l * Nat.card (WitnessIndex L), fun M _ _ hdeg x => ?_⟩
  let fiber (idx : WitnessIndex L) :=
    {t : Fin idx.1.1 → M // RelMap idx.1.2 t ∧ t idx.2.val.1 = x}
  let W := Σ idx : WitnessIndex L, fiber idx
  have hwit : ∀ y : (gaifmanGraph L M).neighborSet x,
      ∃ w : W, w.2.val w.1.2.val.2 = y.val := by
    rintro ⟨y, hy⟩
    rw [SimpleGraph.mem_neighborSet, gaifmanGraph_adj] at hy
    obtain ⟨hxy, m, R, t, hR, ⟨i, rfl⟩, j, rfl⟩ := hy
    have hij : i ≠ j := fun h => hxy (congrArg t h)
    exact ⟨⟨⟨⟨m, R⟩, ⟨(i, j), hij⟩⟩, ⟨t, hR, rfl⟩⟩, rfl⟩
  let inj : (gaifmanGraph L M).neighborSet x → W := fun y => Classical.choose (hwit y)
  have hinj : Function.Injective inj := fun y₁ y₂ heq => by
    apply Subtype.ext
    have h1 : (inj y₁).2.val (inj y₁).1.2.val.2 = y₁.val := Classical.choose_spec (hwit y₁)
    have h2 : (inj y₂).2.val (inj y₂).1.2.val.2 = y₂.val := Classical.choose_spec (hwit y₂)
    rw [← h1, ← h2]
    exact congrArg (fun w : W => w.2.val w.1.2.val.2) heq
  have : ∀ idx : WitnessIndex L, Finite (fiber idx) := fun idx => Subtype.finite
  have hle : Nat.card ((gaifmanGraph L M).neighborSet x) ≤ Nat.card W :=
    Nat.card_le_card_of_injective inj hinj
  have hbound : ∀ idx : WitnessIndex L, Nat.card (fiber idx) ≤ l := fun idx =>
    hdeg _ ⟨idx.1.1, idx.1.2, idx.2.val.1, x, rfl⟩
  have : Fintype (WitnessIndex L) := Fintype.ofFinite (WitnessIndex L)
  have : Fintype M := Fintype.ofFinite M
  have (idx : WitnessIndex L) : Fintype (fiber idx) := Fintype.ofFinite (fiber idx)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma] at hle
  calc Nat.card ((gaifmanGraph L M).neighborSet x)
      ≤ ∑ idx : WitnessIndex L, Fintype.card (fiber idx) := by
        simpa only [Nat.card_eq_fintype_card] using hle
    _ ≤ ∑ _idx : WitnessIndex L, l := Finset.sum_le_sum fun idx _ => by
        rw [← Nat.card_eq_fintype_card]
        exact hbound idx
    _ = l * Nat.card (WitnessIndex L) := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
          mul_comm]

private theorem ncard_insert_neighborSet_le {M : Type w} [L.Structure M] {l : ℕ}
    (hdeg : HasBoundedGaifmanDegree L l M) (a : M) :
    (insert a ((gaifmanGraph L M).neighborSet a)).ncard ≤ l + 1 := by
  have hcard : ({a} ∪ (gaifmanGraph L M).neighborSet a).ncard ≤
      ({a} : Set M).ncard + ((gaifmanGraph L M).neighborSet a).ncard :=
    Set.ncard_union_le _ _
  rw [← Set.insert_eq, Set.ncard_singleton] at hcard
  have hg := hdeg a
  rw [Nat.card_coe_set_eq] at hg
  omega

/-- Uniform Gaifman-graph-degree bounds imply uniform relation-degree bounds over a language with
finitely many relation symbols ([Libkin, Lemma 4.15][Libkin2004]). -/
theorem exists_hasBoundedRelDegree_of_gaifmanDegree [Finite (Σ m, L.Relations m)] (l : ℕ) :
    ∃ B : ℕ, ∀ (M : Type w) [L.Structure M] [Finite M],
      HasBoundedGaifmanDegree L l M → HasBoundedRelDegree L B M := by
  classical
  refine ⟨(l + 1) ^ maxRelArity L, fun M _ _ hdeg d ⟨m, R, i, a, hd⟩ => ?_⟩
  subst hd
  let Nb := {y : M // y ∈ insert a ((gaifmanGraph L M).neighborSet a)}
  let f : {t : Fin m → M // RelMap R t ∧ t i = a} → (Fin m → Nb) := fun t j =>
    ⟨t.val j, by
      rcases eq_or_ne (t.val j) a with hja | hja
      · exact Set.mem_insert_iff.2 (.inl hja)
      · rw [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, gaifmanGraph_adj]
        exact .inr ⟨hja.symm, m, R, t.val, t.property.1, ⟨i, t.property.2⟩, j, rfl⟩⟩
  have hinj : Function.Injective f := fun t₁ t₂ heq =>
    Subtype.ext (funext fun j => congrArg Subtype.val (congrFun heq j))
  have hnb : Nat.card Nb ≤ l + 1 := by
    rw [Nat.card_coe_set_eq]
    exact ncard_insert_neighborSet_le hdeg a
  calc relDeg (RelMap R) i a
      ≤ Nat.card (Fin m → Nb) := Nat.card_le_card_of_injective f hinj
    _ = (Nat.card Nb) ^ m := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (l + 1) ^ m := Nat.pow_le_pow_left hnb m
    _ ≤ (l + 1) ^ maxRelArity L := Nat.pow_le_pow_right (by omega) (le_maxRelArity R)

/-- The **bounded number of degrees property (BNDP)** ([Libkin, Definition 4.16][Libkin2004]):
for every `l`, there is a bound `c` on the cardinality of `degreeSet (Q M)` across all finite
structures `M` with relation degrees at most `l` (`STRUCT_l[σ]`). -/
@[expose] def HasBNDP (L : Language.{u, v}) {k : ℕ}
    (Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop) : Prop :=
  ∀ l : ℕ, ∃ c : ℕ, ∀ (M : Type w) [L.Structure M] [Finite M],
    HasBoundedRelDegree L l M → (degreeSet (Q M)).ncard ≤ c

/-- Over a vocabulary with finitely many relation symbols, `HasBNDP` is equivalent to the same
condition stated with Gaifman-graph-degree bounds ([Libkin, Lemma 4.15][Libkin2004]). -/
theorem hasBNDP_iff_gaifman [Finite (Σ m, L.Relations m)] {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} :
    HasBNDP L Q ↔ ∀ l : ℕ, ∃ c : ℕ, ∀ (M : Type w) [L.Structure M] [Finite M],
      HasBoundedGaifmanDegree L l M → (degreeSet (Q M)).ncard ≤ c := by
  constructor
  · intro h l
    obtain ⟨B, hB⟩ := exists_hasBoundedRelDegree_of_gaifmanDegree.{u, v, w} (L := L) l
    obtain ⟨c, hc⟩ := h B
    exact ⟨c, fun M _ _ hdeg => hc M (hB M hdeg)⟩
  · intro h l
    obtain ⟨B, hB⟩ := exists_hasBoundedGaifmanDegree_of_relDegree.{u, v, w} (L := L) l
    obtain ⟨c, hc⟩ := h B
    exact ⟨c, fun M _ _ hdeg => hc M (hB M hdeg)⟩

end DegreeSet

/-! ### Claim 4.18, Theorem 4.17, and Corollary 4.19 -/

section BNDP

/-- Iterated neighborhood radius for `Claim 4.18`:
`iterHanfRadius d 0 = d` and `iterHanfRadius d (m + 1) = 3 * iterHanfRadius d m + 1`. -/
@[expose] def iterHanfRadius (d : ℕ) : ℕ → ℕ
  | 0 => d
  | m + 1 => 3 * iterHanfRadius d m + 1

private theorem nbhdIso_comp_equiv {M : Type*} {N : Type*} [L.Structure M] [L.Structure N]
    {d k k' : ℕ} (e : Fin k' ≃ Fin k) {a : Fin k → M} {b : Fin k → N} (H : NbhdIso L d a b) :
    NbhdIso L d (a ∘ e) (b ∘ e) := by
  obtain ⟨h, Hh⟩ := nbhdIso_iff.1 H
  have hba : ball L (a ∘ e) d = ball L a d := Set.ext fun z => by
    simp only [mem_ball]
    exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨i, hi⟩ =>
      ⟨e.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩⟩
  have hbb : ball L (b ∘ e) d = ball L b d := Set.ext fun z => by
    simp only [mem_ball]
    exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨i, hi⟩ =>
      ⟨e.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩⟩
  exact nbhdIso_iff.2 ⟨h, ⟨hba ▸ hbb ▸ Hh.bijOn, fun j => Hh.map_tuple (e j),
    fun R t ht => Hh.relMap_iff R t (fun i => hba ▸ ht i)⟩⟩

private theorem fin_append_apply {α : Type*} {n m : ℕ} (a : Fin n → α) (b : Fin m → α)
    (i : Fin (n + m)) :
    Fin.append a b i =
      if h : i.val < n then a ⟨i.val, h⟩ else b ⟨i.val - n, by omega⟩ := by
  induction i using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    split_ifs with h
    · rfl
    · exact absurd j.isLt h
  | right j =>
    rw [Fin.append_right]
    split_ifs with h
    · exact absurd h (by simp only [Fin.val_natAdd]; omega)
    · exact congrArg b (Fin.ext (by simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]))

private theorem fin_snoc_apply {α : Type*} {n : ℕ} (a : Fin n → α) (x : α) (i : Fin (n + 1)) :
    (Fin.snoc a x : Fin (n + 1) → α) i = if h : i.val < n then a ⟨i.val, h⟩ else x := by
  rcases lt_or_ge i.val n with hi | hi
  · obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.castSucc = i := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    rw [Fin.snoc_castSucc (α := fun _ => α)]
    split_ifs with h
    · rfl
    · exact absurd j.isLt h
  · obtain rfl : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [Fin.snoc_last (α := fun _ => α)]
    split_ifs with h
    · exact absurd h (by simp only [Fin.val_last, lt_self_iff_false, not_false_eq_true])
    · rfl

private theorem fin_append_snoc {α : Type*} {n m : ℕ} (a : Fin n → α) (x : α)
    (c : Fin (m + 1) → α) :
    Fin.append (Fin.snoc a x) c ∘ finCongr (by omega : n + (m + 2) = n + 1 + (m + 1)) =
      Fin.append a (Fin.cons x c) := by
  ext i
  simp only [Function.comp_apply, fin_append_apply, finCongr_apply, Fin.val_cast]
  split_ifs with h1 h2
  · rw [fin_snoc_apply]
    split_ifs with h3
    · rfl
    · exact absurd h2 h3
  · rw [fin_snoc_apply]
    split_ifs with h3
    · exact absurd h3 h2
    · have hi : i.val = n := by omega
      have hz : (⟨i.val - n, by omega⟩ : Fin (m + 2)) = 0 :=
        Fin.ext (by simp only [hi, Nat.sub_self, Fin.val_zero])
      rw [hz, Fin.cons_zero]
  · exact absurd (by omega : i.val < n + 1) h1
  · have hj : (⟨i.val - n, by omega⟩ : Fin (m + 2)) =
        Fin.succ ⟨i.val - (n + 1), by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hj, Fin.cons_succ]

private theorem hanfEquiv_exists_tupleEquiv {M : Type*} {N : Type*} [L.Structure M]
    [L.Structure N] [Finite M] {d : ℕ} :
    ∀ (m : ℕ) {n : ℕ} {a : Fin n → M} {b : Fin n → N},
      HanfEquiv L (iterHanfRadius d m) a b →
        ∃ π : (Fin (m + 1) → M) ≃ (Fin (m + 1) → N),
          ∀ c, NbhdIso L d (Fin.append a c) (Fin.append b (π c))
  | 0, n, a, b, H => by
    obtain ⟨f, hf⟩ := hanfEquiv_iff.1 H
    let π : (Fin 1 → M) ≃ (Fin 1 → N) :=
      { toFun := fun c _ => f (c 0)
        invFun := fun c' _ => f.symm (c' 0)
        left_inv := fun c => funext fun i => by fin_cases i; exact f.symm_apply_apply _
        right_inv := fun c' => funext fun i => by fin_cases i; exact f.apply_symm_apply _ }
    refine ⟨π, fun c => ?_⟩
    have ha : Fin.append a c = Fin.snoc a (c 0) := by
      ext i
      simp only [fin_append_apply, fin_snoc_apply]
      split_ifs <;> first | rfl | exact congrArg c (Fin.ext (by omega))
    have hb : Fin.append b (π c) = Fin.snoc b (f (c 0)) := by
      ext i
      simp only [fin_append_apply, fin_snoc_apply]
      split_ifs <;> rfl
    rw [ha, hb]
    exact hf (c 0)
  | m + 1, n, a, b, H => by
    obtain ⟨f, hf⟩ := H.exists_equiv
    have ih := fun x : M => hanfEquiv_exists_tupleEquiv m (hf x)
    let π₁ := fun x : M => Classical.choose (ih x)
    have hπ₁ := fun x : M => Classical.choose_spec (ih x)
    let π : (Fin (m + 2) → M) ≃ (Fin (m + 2) → N) :=
      { toFun := fun c => Fin.cons (f (c 0)) (π₁ (c 0) (Fin.tail c))
        invFun := fun c' =>
          let x := f.symm (c' 0)
          Fin.cons x ((π₁ x).symm (Fin.tail c'))
        left_inv := fun c => by
          simp only [Fin.cons_zero, Equiv.symm_apply_apply, Fin.tail_cons]
          exact Fin.cons_self_tail c
        right_inv := fun c' => by
          simp only [Fin.cons_zero, Fin.tail_cons, Equiv.apply_symm_apply]
          exact Fin.cons_self_tail c' }
    refine ⟨π, fun c => ?_⟩
    have hc := nbhdIso_comp_equiv (finCongr (by omega : n + (m + 2) = n + 1 + (m + 1)))
      (hπ₁ (c 0) (Fin.tail c))
    rw [fin_append_snoc, fin_append_snoc, Fin.cons_self_tail c] at hc
    exact hc

private def fixCoordEquiv {α : Type*} {m : ℕ} (i : Fin (m + 1)) (z : α) :
    {t : Fin (m + 1) → α // t i = z} ≃ (Fin m → α) where
  toFun t j := t.val (i.succAbove j)
  invFun c := ⟨Fin.insertNth (α := fun _ => α) i z c,
    Fin.insertNth_apply_same (α := fun _ => α) i z c⟩
  left_inv t := by
    apply Subtype.ext
    ext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp only [Fin.insertNth_apply_same (α := fun _ => α)]; exact t.property.symm
    · simp only [Fin.insertNth_apply_succAbove (α := fun _ => α)]
  right_inv c := funext fun j => by
    simp only [Fin.insertNth_apply_succAbove (α := fun _ => α)]

private def consToInsertEquiv {m : ℕ} (i : Fin (m + 1)) : Fin (m + 1) ≃ Fin (1 + m) :=
  let e : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := Fin.insertNth (α := fun _ => Fin (m + 1)) i 0 Fin.succ
      invFun := Fin.cons (α := fun _ => Fin (m + 1)) i i.succAbove
      left_inv := fun j => by
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
        · simp only [Fin.insertNth_apply_same, Fin.cons_zero]
        · simp only [Fin.insertNth_apply_succAbove, Fin.cons_succ]
      right_inv := fun p => by
        induction p using Fin.cases with
        | zero => simp only [Fin.cons_zero, Fin.insertNth_apply_same]
        | succ k => simp only [Fin.cons_succ, Fin.insertNth_apply_succAbove] }
  e.trans (finCongr (by omega))

private theorem consToInsertEquiv_self {m : ℕ} (i : Fin (m + 1)) :
    (consToInsertEquiv i i).val = 0 := by
  simp only [consToInsertEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  change (Fin.insertNth (α := fun _ => Fin (m + 1)) i 0 Fin.succ i).val = 0
  rw [Fin.insertNth_apply_same (α := fun _ => Fin (m + 1))]
  rfl

private theorem consToInsertEquiv_succAbove {m : ℕ} (i : Fin (m + 1)) (k : Fin m) :
    (consToInsertEquiv i (i.succAbove k)).val = k.val + 1 := by
  simp only [consToInsertEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  change (Fin.insertNth (α := fun _ => Fin (m + 1)) i 0 Fin.succ (i.succAbove k)).val = k.val + 1
  rw [Fin.insertNth_apply_succAbove (α := fun _ => Fin (m + 1))]
  rfl

/-- [Libkin, Claim 4.18][Libkin2004]: if single points `x` and `y` in a finite structure `M` have
isomorphic radius-`iterHanfRadius d (k - 1)` neighborhoods, then for every coordinate `i : Fin k`
there is a bijection `{t : Fin k → M // t i = x} ≃ {t' : Fin k → M // t' i = y}` that
preserves radius-`d` neighborhood isomorphism on the full `k`-tuples. -/
theorem NbhdIso.exists_tupleEquiv {M : Type w} [L.Structure M] [Finite M] {k d : ℕ}
    (i : Fin k) {x y : M} (h : NbhdIso L (iterHanfRadius d (k - 1)) ![x] ![y]) :
    ∃ π : {t : Fin k → M // t i = x} ≃ {t' : Fin k → M // t' i = y},
      ∀ t : {t : Fin k → M // t i = x}, NbhdIso L d t.val (π t).val := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel i.pos).symm⟩
  cases m with
  | zero =>
    refine ⟨(fixCoordEquiv i x).trans (fixCoordEquiv i y).symm, fun t => ?_⟩
    obtain rfl : i = 0 := Fin.ext (by omega)
    have hx : t.val = ![x] := funext fun j => by
      obtain rfl : j = 0 := Fin.ext (by omega); exact t.property
    have hy : ((fixCoordEquiv 0 y).symm ((fixCoordEquiv 0 x) t)).val = ![y] :=
      funext fun j => by
        obtain rfl : j = 0 := Fin.ext (by omega)
        exact ((fixCoordEquiv 0 y).symm ((fixCoordEquiv 0 x) t)).property
    simpa only [Equiv.trans_apply, hx, hy, Nat.add_sub_cancel, iterHanfRadius] using h
  | succ m' =>
    have hH : HanfEquiv L (iterHanfRadius d m') ![x] ![y] :=
      hanfEquiv_of_nbhdIso (Equiv.refl M) (fun _ => NbhdIso.refl _ _) h
    obtain ⟨π, hπ⟩ := hanfEquiv_exists_tupleEquiv m' hH
    refine ⟨(fixCoordEquiv i x).trans (π.trans (fixCoordEquiv i y).symm), fun t => ?_⟩
    have hiso := nbhdIso_comp_equiv (consToInsertEquiv i) (hπ (fixCoordEquiv i x t))
    have ht1 : Fin.append ![x] (fixCoordEquiv i x t) ∘ consToInsertEquiv i = t.val := by
      ext j
      simp only [Function.comp_apply, fin_append_apply]
      rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k', rfl⟩
      · simp only [hj, consToInsertEquiv_self, Nat.zero_lt_one, dite_true]
        exact t.property.symm
      · simp only [consToInsertEquiv_succAbove]
        split_ifs with hlt
        · exact absurd hlt (by omega)
        · exact congrArg (fun idx => t.val (i.succAbove idx))
            (Fin.ext (Nat.add_sub_cancel k'.val 1))
    have ht2 : Fin.append ![y] (π (fixCoordEquiv i x t)) ∘ consToInsertEquiv i =
        ((fixCoordEquiv i y).symm (π (fixCoordEquiv i x t))).val := by
      ext j
      simp only [Function.comp_apply, fin_append_apply]
      rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k', rfl⟩
      · simp only [hj, consToInsertEquiv_self, Nat.zero_lt_one, dite_true]
        exact ((fixCoordEquiv i y).symm (π (fixCoordEquiv i x t))).property.symm
      · simp only [consToInsertEquiv_succAbove]
        split_ifs with hlt
        · exact absurd hlt (by omega)
        · have hk' : (⟨k'.val + 1 - 1, by omega⟩ : Fin (m' + 1)) = k' :=
            Fin.ext (Nat.add_sub_cancel k'.val 1)
          rw [hk']
          exact (Fin.insertNth_apply_succAbove (α := fun _ => M) i y
            (π (fixCoordEquiv i x t)) k').symm
    simpa only [Equiv.trans_apply, ht1, ht2] using hiso

private theorem isGaifmanLocal_relDeg_eq_of_nbhdIso {k d : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (hQ : IsGaifmanLocalAt L d Q)
    (M : Type w) [L.Structure M] [Finite M] (i : Fin k) {x y : M}
    (hxy : NbhdIso L (iterHanfRadius d (k - 1)) ![x] ![y]) :
    relDeg (Q M) i x = relDeg (Q M) i y := by
  obtain ⟨π, hπ⟩ := NbhdIso.exists_tupleEquiv i hxy
  have hiff : ∀ t : {t : Fin k → M // t i = x}, Q M t.val ↔ Q M (π t).val :=
    fun t => hQ M t.val (π t).val (hπ t)
  refine Nat.card_congr ?_
  exact
    { toFun := fun t => ⟨(π ⟨t.val, t.property.2⟩).val,
        ⟨(hiff ⟨t.val, t.property.2⟩).1 t.property.1, (π ⟨t.val, t.property.2⟩).property⟩⟩
      invFun := fun t' => ⟨(π.symm ⟨t'.val, t'.property.2⟩).val,
        ⟨(hiff (π.symm ⟨t'.val, t'.property.2⟩)).2
          (by simpa only [Equiv.apply_symm_apply] using t'.property.1),
          (π.symm ⟨t'.val, t'.property.2⟩).property⟩⟩
      left_inv := fun t => Subtype.ext <| by
        simpa only [Subtype.coe_eta] using congrArg Subtype.val
          (π.symm_apply_apply ⟨t.val, t.property.2⟩)
      right_inv := fun t' => Subtype.ext <| by
        simpa only [Subtype.coe_eta] using congrArg Subtype.val
          (π.apply_symm_apply ⟨t'.val, t'.property.2⟩) }

private theorem ncard_ball_const_le {M : Type w} [L.Structure M] [Finite M] {l : ℕ}
    (hdeg : HasBoundedGaifmanDegree L l M) (x : M) :
    ∀ r : ℕ, (ball L (fun _ : Fin 1 => x) r).ncard ≤ (l + 1) ^ r
  | 0 => by
    have hball : ball L (fun _ : Fin 1 => x) 0 = {x} := Set.ext fun z => by
      rw [mem_ball_const, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff, Set.mem_singleton_iff, eq_comm]
    rw [hball, Set.ncard_singleton, pow_zero]
  | r + 1 => by
    classical
    let step (y : ball L (fun _ : Fin 1 => x) r) : Set M :=
      insert y.val ((gaifmanGraph L M).neighborSet y.val)
    have hsub : ball L (fun _ : Fin 1 => x) (r + 1) ⊆ ⋃ y, step y := by
      intro z hz
      rw [mem_ball_const, SimpleGraph.edist_comm] at hz
      have hne : (gaifmanGraph L M).edist z x ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hz
      obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      have hwlen : w.length ≤ r + 1 := by
        rw [← Nat.cast_le (α := ℕ∞), hw]
        exact hz
      cases w with
      | nil => exact Set.mem_iUnion.2 ⟨⟨x, mem_ball_self _ r 0⟩, Set.mem_insert _ _⟩
      | @cons _ y _ hzy q =>
        have hy : y ∈ ball L (fun _ : Fin 1 => x) r := by
          rw [mem_ball_const, SimpleGraph.edist_comm]
          have hq := SimpleGraph.edist_le q
          have hlen : q.length ≤ r := by
            simpa only [SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right] using hwlen
          exact hq.trans (Nat.cast_le.2 hlen)
        exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, Set.mem_insert_iff.2 (.inr hzy.symm)⟩
    have hstep : ∀ y : ball L (fun _ : Fin 1 => x) r, (step y).ncard ≤ l + 1 := fun y =>
      ncard_insert_neighborSet_le hdeg y.val
    have ih := ncard_ball_const_le hdeg x r
    have : Fintype M := Fintype.ofFinite M
    have hfinSub : (ball L (fun _ : Fin 1 => x) (r + 1)).toFinset ⊆
        Finset.univ.biUnion fun y : ball L (fun _ : Fin 1 => x) r => (step y).toFinset := by
      intro z hz
      rw [Set.mem_toFinset] at hz
      obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (hsub hz)
      exact Finset.mem_biUnion.2 ⟨y, Finset.mem_univ y, Set.mem_toFinset.2 hy⟩
    calc (ball L (fun _ : Fin 1 => x) (r + 1)).ncard
        = (ball L (fun _ : Fin 1 => x) (r + 1)).toFinset.card :=
            Set.ncard_eq_toFinset_card' _
      _ ≤ (Finset.univ.biUnion fun y : ball L (fun _ : Fin 1 => x) r =>
            (step y).toFinset).card := Finset.card_le_card hfinSub
      _ ≤ ∑ y : ball L (fun _ : Fin 1 => x) r, (step y).toFinset.card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _y : ball L (fun _ : Fin 1 => x) r, (l + 1) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [← Set.ncard_eq_toFinset_card']
            exact hstep y
      _ = (ball L (fun _ : Fin 1 => x) r).ncard * (l + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
              ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      _ ≤ (l + 1) ^ r * (l + 1) := Nat.mul_le_mul_right _ ih
      _ = (l + 1) ^ (r + 1) := (pow_succ (l + 1) r).symm

private structure BoundedNbhdData (L : Language.{u, v}) (B : ℕ) : Type v where
  size : Fin (B + 1)
  center : Fin (B + 1)
  rels : ∀ (p : Σ m, L.Relations m), (Fin p.1 → Fin (B + 1)) → Prop

private instance finite_boundedNbhdData [Finite (Σ m, L.Relations m)] (B : ℕ) :
    Finite (BoundedNbhdData L B) := by
  let E : BoundedNbhdData L B ≃
      Σ (s : Fin (B + 1)),
        Fin (B + 1) × (∀ p : Σ m, L.Relations m, (Fin p.1 → Fin (B + 1)) → Prop) :=
    { toFun := fun d => ⟨d.size, d.center, d.rels⟩
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ E.symm

private noncomputable def ballEquivFin {M : Type w} [L.Structure M] [Finite M] (r : ℕ) (x : M) :
    ball L (fun _ : Fin 1 => x) r ≃ Fin (ball L (fun _ : Fin 1 => x) r).ncard :=
  Finite.equivFinOfCardEq (by simp only [Nat.card_coe_set_eq])

private noncomputable def boundedNbhdCode {M : Type w} [L.Structure M] [Finite M] {r l : ℕ}
    (hdeg : HasBoundedGaifmanDegree L l M) (x : M) : BoundedNbhdData L ((l + 1) ^ r) :=
  letI := Classical.propDecidable
  let s : ℕ := (ball L (fun _ : Fin 1 => x) r).ncard
  have hs : s ≤ (l + 1) ^ r := ncard_ball_const_le hdeg x r
  let e := ballEquivFin (L := L) r x
  { size := ⟨s, Nat.lt_succ_of_le hs⟩
    center := (e ⟨x, mem_ball_self _ r 0⟩).castLE (Nat.le_succ_of_le hs)
    rels := fun p t =>
      if h : ∀ j, (t j).val < s then RelMap p.2 (fun j => (e.symm ⟨(t j).val, h j⟩).val)
      else False }

private theorem nbhdIso_of_boundedNbhdCode_eq {M : Type w} [L.Structure M] [Finite M] {r l : ℕ}
    (hdeg : HasBoundedGaifmanDegree L l M) {x y : M}
    (heq : boundedNbhdCode hdeg (r := r) x = boundedNbhdCode hdeg (r := r) y) :
    NbhdIso L r ![x] ![y] := by
  classical
  have hx_eq : (![x] : Fin 1 → M) = fun _ => x := funext fun j => by fin_cases j; rfl
  have hy_eq : (![y] : Fin 1 → M) = fun _ => y := funext fun j => by fin_cases j; rfl
  rw [hx_eq, hy_eq]
  let Sx := ball L (fun _ : Fin 1 => x) r
  let Sy := ball L (fun _ : Fin 1 => y) r
  have hsx : Sx.ncard ≤ (l + 1) ^ r := ncard_ball_const_le hdeg x r
  let ex := ballEquivFin (L := L) r x
  let ey := ballEquivFin (L := L) r y
  have hsize : Sx.ncard = Sy.ncard := congrArg (fun d => d.size.val) heq
  have hcenter : (ex ⟨x, mem_ball_self _ r 0⟩).val = (ey ⟨y, mem_ball_self _ r 0⟩).val :=
    congrArg (fun d => d.center.val) heq
  let fwd : Sx → Sy := fun u => ey.symm ⟨(ex u).val, hsize ▸ (ex u).isLt⟩
  let bwd : Sy → Sx := fun v => ex.symm ⟨(ey v).val, hsize.symm ▸ (ey v).isLt⟩
  let h : M → M := fun u => if hu : u ∈ Sx then (fwd ⟨u, hu⟩).val else y
  have h_apply : ∀ u (hu : u ∈ Sx), h u = (fwd ⟨u, hu⟩).val := fun u hu => by
    dsimp only [h]; split_ifs; rfl
  refine nbhdIso_iff.2 ⟨h, ⟨⟨fun u hu => ?_, fun u₁ hu₁ u₂ hu₂ huv => ?_, fun v hv => ?_⟩,
      fun i => ?_, fun {m} R t ht => ?_⟩⟩
  · rw [h_apply u hu]
    exact (fwd ⟨u, hu⟩).property
  · rw [h_apply u₁ hu₁, h_apply u₂ hu₂] at huv
    have hf : fwd ⟨u₁, hu₁⟩ = fwd ⟨u₂, hu₂⟩ := Subtype.ext huv
    have h1 : ey (fwd ⟨u₁, hu₁⟩) = ey (fwd ⟨u₂, hu₂⟩) := congrArg ey hf
    have h2 : ex ⟨u₁, hu₁⟩ = ex ⟨u₂, hu₂⟩ := by
      apply Fin.ext
      simpa only [fwd, Equiv.apply_symm_apply] using congrArg Fin.val h1
    exact congrArg Subtype.val (ex.injective h2)
  · refine ⟨(bwd ⟨v, hv⟩).val, (bwd ⟨v, hv⟩).property, ?_⟩
    rw [h_apply (bwd ⟨v, hv⟩).val (bwd ⟨v, hv⟩).property]
    have hinv : fwd (bwd ⟨v, hv⟩) = ⟨v, hv⟩ := by
      apply ey.injective
      apply Fin.ext
      simp only [fwd, bwd, Equiv.apply_symm_apply]
    exact congrArg Subtype.val hinv
  · rw [h_apply x (mem_ball_self (fun _ : Fin 1 => x) r 0)]
    have hpt : fwd ⟨x, mem_ball_self _ r 0⟩ = ⟨y, mem_ball_self _ r 0⟩ := by
      apply ey.injective
      apply Fin.ext
      simpa only [fwd, Equiv.apply_symm_apply] using hcenter
    exact congrArg Subtype.val hpt
  · have hcomp : h ∘ t = fun j => (fwd ⟨t j, ht j⟩).val :=
      funext fun j => h_apply (t j) (ht j)
    rw [hcomp]
    let u : Fin m → Fin ((l + 1) ^ r + 1) :=
      fun j => (ex ⟨t j, ht j⟩).castLE (Nat.le_succ_of_le hsx)
    have hu_x : ∀ j, (u j).val < Sx.ncard := fun j => (ex ⟨t j, ht j⟩).isLt
    have hu_y : ∀ j, (u j).val < Sy.ncard := fun j => hsize ▸ hu_x j
    have hrel := congrArg (fun d => d.rels ⟨m, R⟩ u) heq
    dsimp only [boundedNbhdCode] at hrel
    have hrel_pos : RelMap R (fun j => (ex.symm ⟨(u j).val, hu_x j⟩).val) =
        RelMap R (fun j => (ey.symm ⟨(u j).val, hu_y j⟩).val) := by
      have hu_x' : ∀ j, (u j).val < (ball L (fun _ : Fin 1 => x) r).ncard := hu_x
      have hu_y' : ∀ j, (u j).val < (ball L (fun _ : Fin 1 => y) r).ncard := hu_y
      split_ifs at hrel
      exact hrel
    have hlhs : (fun j => (ex.symm ⟨(u j).val, hu_x j⟩).val) = t := funext fun j => by
      have hsub : (⟨(u j).val, hu_x j⟩ : Fin Sx.ncard) = ex ⟨t j, ht j⟩ := Fin.ext rfl
      rw [hsub, ex.symm_apply_apply]
    have hrhs : (fun j => (ey.symm ⟨(u j).val, hu_y j⟩).val) =
        fun j => (fwd ⟨t j, ht j⟩).val := rfl
    rw [hlhs, hrhs] at hrel_pos
    exact (Eq.to_iff hrel_pos).symm

/-- **Bounded number of degrees property for Gaifman-local queries**
([Libkin, Theorem 4.17][Libkin2004]): every Gaifman-local query over a vocabulary with finitely
many relation symbols has the BNDP. -/
theorem IsGaifmanLocalAt.hasBNDP [Finite (Σ m, L.Relations m)] {k d : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (hQ : IsGaifmanLocalAt L d Q) :
    HasBNDP L Q := by
  intro l
  obtain ⟨B, hB⟩ := exists_hasBoundedGaifmanDegree_of_relDegree.{u, v, w} (L := L) l
  let r := iterHanfRadius d (k - 1)
  refine ⟨k * Nat.card (BoundedNbhdData L ((B + 1) ^ r)), fun M _ _ hdeg => ?_⟩
  have hG : HasBoundedGaifmanDegree L B M := hB M hdeg
  let code : M → BoundedNbhdData L ((B + 1) ^ r) := boundedNbhdCode hG
  let img := {b : BoundedNbhdData L ((B + 1) ^ r) // ∃ x : M, code x = b}
  let g : Fin k × img → ℕ := fun p => relDeg (Q M) p.1 (Classical.choose p.2.property)
  have hsub : degreeSet (Q M) ⊆ Set.range g := by
    rintro _ ⟨i, x, rfl⟩
    have hx : ∃ x' : M, code x' = code x := ⟨x, rfl⟩
    refine ⟨⟨i, ⟨code x, hx⟩⟩, ?_⟩
    exact isGaifmanLocal_relDeg_eq_of_nbhdIso hQ M i
      (nbhdIso_of_boundedNbhdCode_eq hG (Classical.choose_spec hx))
  have himg : Nat.card img ≤ Nat.card (BoundedNbhdData L ((B + 1) ^ r)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hrange : (Set.range g).ncard ≤ Nat.card (Fin k × img) := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization g)
      Set.rangeFactorization_surjective
  calc (degreeSet (Q M)).ncard
      ≤ (Set.range g).ncard := Set.ncard_le_ncard hsub
    _ ≤ Nat.card (Fin k × img) := hrange
    _ = k * Nat.card img := by rw [Nat.card_prod, Nat.card_fin]
    _ ≤ k * Nat.card (BoundedNbhdData L ((B + 1) ^ r)) := Nat.mul_le_mul_left k himg

/-- Every Gaifman-local query over a vocabulary with finitely many relation symbols has the BNDP
([Libkin, Theorem 4.17][Libkin2004]). -/
theorem IsGaifmanLocal.hasBNDP [Finite (Σ m, L.Relations m)] {k : ℕ}
    {Q : ∀ (M : Type w) [L.Structure M], (Fin k → M) → Prop} (hQ : IsGaifmanLocal L Q) :
    HasBNDP L Q :=
  let ⟨_, hd⟩ := hQ; hd.hasBNDP

/-- Every first-order formula over a finite relational language defines a query having the BNDP
([Libkin, Corollary 4.19][Libkin2004]). -/
theorem Formula.hasBNDP [L.IsRelational] [Finite (Σ m, L.Relations m)] {k : ℕ}
    (φ : L.Formula (Fin k)) :
    HasBNDP L (fun (M : Type w) [L.Structure M] a => φ.Realize a) :=
  (isGaifmanLocalAt_formula φ).hasBNDP

end BNDP

end Cslib.Logic.FO.Locality
