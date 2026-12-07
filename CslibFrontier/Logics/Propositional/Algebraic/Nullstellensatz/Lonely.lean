/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import Mathlib.Data.Sym.Card

import CslibFrontier.Foundations.Data.MvPolynomial.CoefficientDegree
import CslibFrontier.Tactic.FinsetCard

/-!
# Algebraic `Lonely` principle on $K_{2m+1}$ and its tight Nullstellensatz degree

This module formalizes the polynomial encoding `lonelyPolys m R` of the **odd-graph matching
(`Lonely`)** contradiction on the complete graph $K_{2m+1}$ without self-loops over a commutative
ring `R` ([Beame, Cook, Edmonds, Impagliazzo and Pitassi, §§2–4][BeameEtAl1998]), and determines its
exact Nullstellensatz refutation degree.

The variables are the unordered non-diagonal pairs `LonelyVar m := {e : Sym2 (Fin (2 * m + 1)) //
¬ e.IsDiag}`, where `X e = 1` indicates that edge `e` belongs to a putative perfect matching of
$K_{2m+1}$. The polynomial system `lonelyPolys m R` consists of:
- **vertex axioms** `lonelyVertexPoly u := 1 - ∑ e ∈ incidentEdges m u, X e` for every vertex
  `u : Fin (2 * m + 1)` (degree `1` for `m ≥ 1`);
- **conflict (matching) axioms** `X e₁ * X e₂` for every pair of distinct edges `e₁ ≠ e₂` sharing
  an endpoint (degree `2`);
- **Boolean axioms** `boolAxiom e := X e ^ 2 - X e` for every edge `e : LonelyVar m`.

## Main definitions

- `Cslib.Logic.PL.Algebraic.LonelyVar`: non-loop edges of $K_{2m+1}$.
- `Cslib.Logic.PL.Algebraic.lonelyEdge`: the edge between two distinct vertices of `K_{2m+1}`.
- `Cslib.Logic.PL.Algebraic.incidentEdges`: the `2 * m` edges incident to a vertex `u`.
- `Cslib.Logic.PL.Algebraic.lonelyVertexPoly`, `Cslib.Logic.PL.Algebraic.lonelyConstraints`,
  `Cslib.Logic.PL.Algebraic.lonelyPolys`: the `Lonely` polynomial system.
- `Cslib.Logic.PL.Algebraic.IsMatching`, `Cslib.Logic.PL.Algebraic.coveredVerts`: partial matchings
  on $K_{2m+1}$ and their covered vertex sets.

## Main results

- `Cslib.Logic.PL.Algebraic.not_isBoolSolution_lonelyConstraints`: `lonelyConstraints m R` has no
  Boolean solution over any nontrivial commutative ring.
- `Cslib.Logic.PL.NS.refutableInDegree_lonelyPolys`: over every commutative ring `R`,
  `lonelyPolys m R` has a Nullstellensatz refutation of degree at most `m + 1`.
- `Cslib.Logic.PL.NS.refutableInDegree_lonelyPolys_iff`: for `1 ≤ m` and every commutative ring `R`
  with `((2 ^ m * m.factorial : ℕ) : R) ≠ 0` (in particular every `CharZero` ring such as `ℚ` or
  `ℤ`), `NS.RefutableInDegree (lonelyPolys m R) d ↔ m + 1 ≤ d` (in the Nullstellensatz degree
  framework of [BeameEtAl1998, §§2–4]).

## References

* [P. Beame, S. Cook, J. Edmonds, R. Impagliazzo, T. Pitassi, *The relative complexity of NP
  search problems*, J. Comput. Syst. Sci. 57(1), 3–19, §§2–4][BeameEtAl1998]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial

namespace Algebraic

/-! ### Edge variables, matchings, and the `Lonely` polynomial system -/

/-- Non-loop edges of the complete graph $K_{2m+1}$. -/
abbrev LonelyVar (m : ℕ) : Type :=
  {e : Sym2 (Fin (2 * m + 1)) // ¬ e.IsDiag}

/-- The unordered edge `{u, v}` between distinct vertices `u ≠ v` of `Fin (2 * m + 1)`. -/
@[expose] def lonelyEdge {m : ℕ} (u v : Fin (2 * m + 1)) (h : u ≠ v) : LonelyVar m :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- The finite set of all non-loop edges incident to vertex `u` in $K_{2m+1}$. -/
@[expose] def incidentEdges (m : ℕ) (u : Fin (2 * m + 1)) : Finset (LonelyVar m) :=
  Finset.univ.filter fun e => u ∈ e.val

/-- A set of edges of $K_{2m+1}$ is a **matching** if no two distinct edges share a vertex. -/
@[expose] def IsMatching {m : ℕ} (S : Finset (LonelyVar m)) : Prop :=
  ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ u : Fin (2 * m + 1), u ∈ e₁.val → u ∈ e₂.val → e₁ = e₂

/-- The set of vertices of $K_{2m+1}$ incident to at least one edge in `S`. -/
@[expose] def coveredVerts {m : ℕ} (S : Finset (LonelyVar m)) : Finset (Fin (2 * m + 1)) :=
  Finset.univ.filter fun u => ∃ e ∈ S, u ∈ e.val

/-- The degree-`1` vertex axiom `1 - ∑ e ∈ incidentEdges m u, X e` asserting that vertex `u` is
covered by at least one edge (when combined with matching and Boolean axioms). -/
@[expose] noncomputable def lonelyVertexPoly {m : ℕ} {R : Type*} [CommRing R]
    (u : Fin (2 * m + 1)) : MvPolynomial (LonelyVar m) R :=
  1 - ∑ e ∈ incidentEdges m u, X e

/-- The list of vertex axioms for `lonelyPolys m R`. -/
@[expose] noncomputable def lonelyVertexPolys (m : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (LonelyVar m) R) :=
  (List.finRange (2 * m + 1)).map lonelyVertexPoly

/-- The list of matching conflict axioms `X e₁ * X e₂` for distinct edges sharing a vertex. -/
@[expose] noncomputable def lonelyConflictPolys (m : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (LonelyVar m) R) :=
  ((Finset.univ : Finset (LonelyVar m × LonelyVar m)).filter fun ⟨e₁, e₂⟩ =>
    e₁ ≠ e₂ ∧ ∃ u : Fin (2 * m + 1), u ∈ e₁.val ∧ u ∈ e₂.val).toList.map
    fun ⟨e₁, e₂⟩ => X e₁ * X e₂

/-- The non-Boolean constraints of `lonelyPolys m R`: vertex and matching-conflict axioms. -/
@[expose] noncomputable def lonelyConstraints (m : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (LonelyVar m) R) :=
  lonelyVertexPolys m R ++ lonelyConflictPolys m R

/-- The algebraic `Lonely` system on $K_{2m+1}$ over `R`: vertex, conflict, and Boolean axioms. -/
@[expose] noncomputable def lonelyPolys (m : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (LonelyVar m) R) :=
  lonelyConstraints m R ++ boolAxioms (LonelyVar m) R

/-! ### Membership, degree, and matching combinatorics -/

section Basic

variable {m : ℕ} {R : Type*} [CommRing R]

theorem mem_incidentEdges {u : Fin (2 * m + 1)} {e : LonelyVar m} :
    e ∈ incidentEdges m u ↔ u ∈ e.val := by
  simp [incidentEdges]

theorem mem_coveredVerts {S : Finset (LonelyVar m)} {u : Fin (2 * m + 1)} :
    u ∈ coveredVerts S ↔ ∃ e ∈ S, u ∈ e.val := by
  simp [coveredVerts]

theorem lonelyEdge_mem_incidentEdges {u v : Fin (2 * m + 1)} (h : u ≠ v) :
    lonelyEdge u v h ∈ incidentEdges m u := by
  simp [incidentEdges, lonelyEdge]

theorem lonelyEdge_comm {u v : Fin (2 * m + 1)} (h : u ≠ v) :
    lonelyEdge u v h = lonelyEdge v u h.symm :=
  Subtype.ext Sym2.eq_swap

theorem lonelyVertexPoly_mem_lonelyPolys (u : Fin (2 * m + 1)) :
    (lonelyVertexPoly u : MvPolynomial (LonelyVar m) R) ∈ lonelyPolys m R := by
  simp [lonelyPolys, lonelyConstraints, lonelyVertexPolys]

theorem lonelyConflict_mem_lonelyPolys {e₁ e₂ : LonelyVar m} (hne : e₁ ≠ e₂)
    {u : Fin (2 * m + 1)} (h₁ : u ∈ e₁.val) (h₂ : u ∈ e₂.val) :
    (X e₁ * X e₂ : MvPolynomial (LonelyVar m) R) ∈ lonelyPolys m R := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_map.mpr ⟨(e₁, e₂), Finset.mem_toList.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hne, u, h₁, h₂⟩), rfl⟩

theorem boolAxiom_mem_lonelyPolys (e : LonelyVar m) :
    (boolAxiom e : MvPolynomial (LonelyVar m) R) ∈ lonelyPolys m R :=
  List.mem_append_right _ (boolAxiom_mem_boolAxioms e)

private theorem mem_lonelyConstraints {p : MvPolynomial (LonelyVar m) R} :
    p ∈ lonelyConstraints m R ↔
      (∃ u : Fin (2 * m + 1), lonelyVertexPoly u = p) ∨
      (∃ e₁ e₂ : LonelyVar m, e₁ ≠ e₂ ∧ (∃ u, u ∈ e₁.val ∧ u ∈ e₂.val) ∧ X e₁ * X e₂ = p) := by
  simp only [lonelyConstraints, lonelyVertexPolys, lonelyConflictPolys, List.mem_append,
    List.mem_map, List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ]
  constructor
  · rintro (h | ⟨⟨e₁, e₂⟩, ⟨hne, hu⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e₁, e₂, hne, hu, rfl⟩
  · rintro (h | ⟨e₁, e₂, hne, hu, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(e₁, e₂), ⟨hne, hu⟩, rfl⟩

private theorem mem_lonelyPolys {p : MvPolynomial (LonelyVar m) R} :
    p ∈ lonelyPolys m R ↔
      p ∈ lonelyConstraints m R ∨ ∃ e : LonelyVar m, boolAxiom e = p := by
  simp only [lonelyPolys, List.mem_append, mem_boolAxioms]

/-- Every vertex axiom of `lonelyPolys m R` has total degree at most `1`. -/
theorem totalDegree_lonelyVertexPoly_le (u : Fin (2 * m + 1)) :
    (lonelyVertexPoly u : MvPolynomial (LonelyVar m) R).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans <|
    max_le (by simp) (totalDegree_finsetSum_le fun e _ => MvPolynomial.totalDegree_X_le e)

/-- Over any nontrivial commutative ring, when `1 ≤ m` every vertex axiom has total degree `1`. -/
private theorem totalDegree_lonelyVertexPoly_eq_one [Nontrivial R] (hm : 1 ≤ m)
    (u : Fin (2 * m + 1)) :
    (lonelyVertexPoly u : MvPolynomial (LonelyVar m) R).totalDegree = 1 := by
  classical
  apply le_antisymm (totalDegree_lonelyVertexPoly_le u)
  let v : Fin (2 * m + 1) := if u.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have huv : u ≠ v := by
    intro h
    dsimp only [v] at h
    split_ifs at h with hu0
    · have := congrArg Fin.val h; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; omega
  let e₀ : LonelyVar m := lonelyEdge u v huv
  have he₀ : e₀ ∈ incidentEdges m u := lonelyEdge_mem_incidentEdges huv
  have hcoeff : (lonelyVertexPoly u : MvPolynomial (LonelyVar m) R).coeff
      (Finsupp.single e₀ 1) = -1 := by
    simp only [lonelyVertexPoly, AddMonoidAlgebra.coeff_sub_apply, coeff_one, coeff_sum, coeff_X]
    have h0ne : (0 : LonelyVar m →₀ ℕ) ≠ Finsupp.single e₀ 1 := by
      intro h0
      have := congrArg (fun s : LonelyVar m →₀ ℕ => s e₀) h0
      simp at this
    rw [ite_eq_right h0ne, zero_sub]
    congr 1
    rw [Finset.sum_eq_single e₀]
    · exact ite_eq_left rfl
    · intro e _ hne
      exact ite_eq_right fun heq => hne (Finsupp.single_left_injective one_ne_zero heq)
    · intro hnot; exact absurd he₀ hnot
  have hmem : Finsupp.single e₀ 1 ∈
      (lonelyVertexPoly u : MvPolynomial (LonelyVar m) R).support := by
    rw [mem_support_iff, hcoeff]; exact neg_ne_zero.mpr one_ne_zero
  have hle : (Finsupp.single e₀ 1).degree ≤
      (lonelyVertexPoly u : MvPolynomial (LonelyVar m) R).totalDegree :=
    MvPolynomial.le_totalDegree hmem
  simpa only [Finsupp.degree_single] using hle

private theorem isMatching_empty : IsMatching (∅ : Finset (LonelyVar m)) := by
  intro e₁ he₁; simp at he₁

private theorem isMatching_mono {S T : Finset (LonelyVar m)} (hT : IsMatching T) (hST : S ⊆ T) :
    IsMatching S :=
  fun e₁ h₁ e₂ h₂ u hu₁ hu₂ => hT e₁ (hST h₁) e₂ (hST h₂) u hu₁ hu₂

private theorem edge_endpoints (e : LonelyVar m) :
    ∃ u v : Fin (2 * m + 1), u ≠ v ∧ e.val = s(u, v) := by
  refine ⟨e.val.out.1, e.val.out.2, ?_, (Quot.out_eq e.val).symm⟩
  intro h
  exact e.property (by rw [← Quot.out_eq e.val]; exact Sym2.mk_isDiag_iff.mpr h)

private theorem other_ne_of_mem {e : LonelyVar m} {u : Fin (2 * m + 1)} (hu : u ∈ e.val) :
    hu.other ≠ u := by
  intro h
  have hs := Sym2.other_spec hu
  rw [h] at hs
  exact e.property (by rw [← hs, Sym2.mk_isDiag_iff])

/-- A matching `S` on $K_{2m+1}$ covers exactly `2 * S.card` vertices. -/
theorem card_coveredVerts_of_isMatching {S : Finset (LonelyVar m)} (hS : IsMatching S) :
    (coveredVerts S).card = 2 * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coveredVerts]
  | insert e S heS ih =>
    have hS' : IsMatching S := isMatching_mono hS (Finset.subset_insert _ _)
    obtain ⟨u, v, huv, heuv⟩ := edge_endpoints e
    have hu_not : u ∉ coveredVerts S := by
      rw [mem_coveredVerts]
      rintro ⟨e', he', hue'⟩
      have heq : e = e' := hS e (Finset.mem_insert_self _ _) e'
        (Finset.mem_insert_of_mem he') u (by rw [heuv]; exact Sym2.mem_mk_left u v) hue'
      exact heS (heq ▸ he')
    have hv_not : v ∉ coveredVerts S := by
      rw [mem_coveredVerts]
      rintro ⟨e', he', hve'⟩
      have heq : e = e' := hS e (Finset.mem_insert_self _ _) e'
        (Finset.mem_insert_of_mem he') v (by rw [heuv]; exact Sym2.mem_mk_right u v) hve'
      exact heS (heq ▸ he')
    have hcov : coveredVerts (insert e S) = insert u (insert v (coveredVerts S)) := by
      ext w
      simp only [mem_coveredVerts, Finset.mem_insert, exists_eq_or_imp, heuv, Sym2.mem_iff]
      tauto
    rw [hcov]
    have hnotu : u ∉ insert v (coveredVerts S) := by simp [huv, hu_not]
    have ih' := ih hS'
    finset_card

/-- Every matching on $K_{2m+1}$ has size at most `m`. -/
theorem card_le_of_isMatching {S : Finset (LonelyVar m)} (hS : IsMatching S) : S.card ≤ m := by
  have hcov : (coveredVerts S).card ≤ 2 * m + 1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (coveredVerts S)
  rw [card_coveredVerts_of_isMatching hS] at hcov
  omega

/-- Every matching on $K_{2m+1}$ leaves at least one vertex uncovered. -/
theorem exists_notMem_coveredVerts_of_isMatching {S : Finset (LonelyVar m)} (hS : IsMatching S) :
    ∃ u : Fin (2 * m + 1), u ∉ coveredVerts S := by
  by_contra! hall
  have huniv : coveredVerts S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  have hcard := card_coveredVerts_of_isMatching hS
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Over any nontrivial commutative ring `R`, `lonelyConstraints m R` has no Boolean solution. -/
theorem not_isBoolSolution_lonelyConstraints [Nontrivial R] (x : LonelyVar m → Bool) :
    ¬ IsBoolSolution (lonelyConstraints m R) x := by
  classical
  intro hx
  let S : Finset (LonelyVar m) := Finset.univ.filter fun e => x e = true
  have hS : IsMatching S := by
    intro e₁ h₁ e₂ h₂ u hu₁ hu₂
    by_contra hne
    have hmem : (X e₁ * X e₂ : MvPolynomial (LonelyVar m) R) ∈ lonelyConstraints m R :=
      mem_lonelyConstraints.mpr (Or.inr ⟨e₁, e₂, hne, ⟨u, hu₁, hu₂⟩, rfl⟩)
    have hev := hx _ hmem
    have hx₁ : x e₁ = true := (Finset.mem_filter.mp h₁).2
    have hx₂ : x e₂ = true := (Finset.mem_filter.mp h₂).2
    simp only [map_mul, eval_X, Cslib.BitString.bitPoint, hx₁, hx₂,
      Cslib.BitString.bitVal_true, one_mul] at hev
    exact one_ne_zero hev
  obtain ⟨u, hu⟩ := exists_notMem_coveredVerts_of_isMatching hS
  have hmem : (lonelyVertexPoly u : MvPolynomial (LonelyVar m) R) ∈ lonelyConstraints m R :=
    mem_lonelyConstraints.mpr (Or.inl ⟨u, rfl⟩)
  have hev := hx _ hmem
  have hzero : ∀ e ∈ incidentEdges m u, Cslib.BitString.bitPoint x e = (0 : R) := by
    intro e he
    have hfalse : x e = false := by
      cases hxe : x e with
      | false => rfl
      | true =>
        exact absurd (mem_coveredVerts.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩,
          mem_incidentEdges.mp he⟩) hu
    simp [Cslib.BitString.bitPoint, hfalse]
  simp only [lonelyVertexPoly, map_sub, map_one, map_sum, eval_X] at hev
  rw [Finset.sum_eq_zero hzero, sub_zero] at hev
  exact one_ne_zero hev

end Basic

end Algebraic

/-! ### 1. Sharp `m + 1` Nullstellensatz degree lower bound -/

section NSLowerBound

open Algebraic

variable {m : ℕ} {R : Type*} [CommRing R]

open Classical in
private noncomputable def lonelyMatchWeight (m : ℕ) (R : Type*) [CommRing R]
    (S : Finset (LonelyVar m)) : R :=
  if IsMatching S then ((2 ^ (m - S.card) * (m - S.card).factorial : ℕ) : R) else 0

private noncomputable def lonelyMatchEval (m : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (LonelyVar m) R →ₗ[R] R where
  toFun p := ∑ μ ∈ p.support, p.coeff μ * lonelyMatchWeight m R μ.support
  map_add' p q := by
    classical
    have h1 : ∑ μ ∈ (p + q).support, (p + q).coeff μ * lonelyMatchWeight m R μ.support =
        ∑ μ ∈ p.support ∪ q.support, (p + q).coeff μ * lonelyMatchWeight m R μ.support :=
      Finset.sum_subset MvPolynomial.support_add fun μ _ h => by
        rw [notMem_support_iff.mp h, zero_mul]
    have h2 : ∑ μ ∈ p.support, p.coeff μ * lonelyMatchWeight m R μ.support =
        ∑ μ ∈ p.support ∪ q.support, p.coeff μ * lonelyMatchWeight m R μ.support :=
      Finset.sum_subset Finset.subset_union_left fun μ _ h => by
        rw [notMem_support_iff.mp h, zero_mul]
    have h3 : ∑ μ ∈ q.support, q.coeff μ * lonelyMatchWeight m R μ.support =
        ∑ μ ∈ p.support ∪ q.support, q.coeff μ * lonelyMatchWeight m R μ.support :=
      Finset.sum_subset Finset.subset_union_right fun μ _ h => by
        rw [notMem_support_iff.mp h, zero_mul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [show (p + q).coeff μ = p.coeff μ + q.coeff μ from (lcoeff R μ).map_add p q, add_mul]
  map_smul' r p := by
    classical
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (r • p).support ⊆ p.support := fun μ hμ => by
      rw [mem_support_iff] at hμ ⊢
      intro h0; exact hμ (by simp [h0])
    have h1 : ∑ μ ∈ (r • p).support, (r • p).coeff μ * lonelyMatchWeight m R μ.support =
        ∑ μ ∈ p.support, (r • p).coeff μ * lonelyMatchWeight m R μ.support :=
      Finset.sum_subset hsub fun μ _ h => by rw [notMem_support_iff.mp h, zero_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun μ _ => by rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        mul_assoc]

private theorem lonelyMatchEval_monomial (μ : LonelyVar m →₀ ℕ) (c : R) :
    lonelyMatchEval m R (monomial μ c) = c * lonelyMatchWeight m R μ.support := by
  classical
  dsimp only [lonelyMatchEval, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∑ s ∈ (monomial μ c).support,
        (monomial μ c).coeff s * lonelyMatchWeight m R s.support =
      ∑ s ∈ ({μ} : Finset (LonelyVar m →₀ ℕ)),
        (monomial μ c).coeff s * lonelyMatchWeight m R s.support :=
    Finset.sum_subset support_monomial_subset fun s _ h => by
      rw [notMem_support_iff.mp h, zero_mul]
  rw [h1, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

private theorem lonelyMatchEval_one :
    lonelyMatchEval m R (1 : MvPolynomial (LonelyVar m) R) =
      ((2 ^ m * m.factorial : ℕ) : R) := by
  classical
  rw [show (1 : MvPolynomial (LonelyVar m) R) = monomial 0 1 from rfl,
    lonelyMatchEval_monomial, one_mul, Finsupp.support_zero, lonelyMatchWeight,
    ite_eq_left isMatching_empty, Finset.card_empty, Nat.sub_zero]

private theorem support_add_single_eq (e : LonelyVar m) (μ : LonelyVar m →₀ ℕ) :
    (Finsupp.single e 1 + μ).support = insert e μ.support := by
  classical
  ext w
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases hew : e = w
  · subst hew; simp
  · simp [hew, eq_comm]

private theorem support_add_single_two_eq (e : LonelyVar m) (μ : LonelyVar m →₀ ℕ) :
    (Finsupp.single e 2 + μ).support = insert e μ.support := by
  classical
  ext w
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases hew : e = w
  · subst hew; simp
  · simp [hew, eq_comm]

private theorem lonelyMatchEval_boolAxiom_mul (e : LonelyVar m)
    (P : MvPolynomial (LonelyVar m) R) :
    lonelyMatchEval m R (boolAxiom e * P) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    have hmul : boolAxiom e * monomial μ c =
        monomial (Finsupp.single e 2 + μ) c - monomial (Finsupp.single e 1 + μ) c := by
      rw [boolAxiom, sq, sub_mul, mul_assoc, X, monomial_mul_monomial, one_mul,
        monomial_mul_monomial, one_mul, ← add_assoc, ← Finsupp.single_add]
    rw [hmul, map_sub, lonelyMatchEval_monomial, lonelyMatchEval_monomial,
      support_add_single_two_eq, support_add_single_eq, sub_self]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

private theorem lonelyMatchEval_conflict_mul {e₁ e₂ : LonelyVar m} (hne : e₁ ≠ e₂)
    {u : Fin (2 * m + 1)} (h₁ : u ∈ e₁.val) (h₂ : u ∈ e₂.val)
    (P : MvPolynomial (LonelyVar m) R) :
    lonelyMatchEval m R (X e₁ * X e₂ * P) = 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    have hmul : X e₁ * X e₂ * monomial μ c =
        monomial (Finsupp.single e₁ 1 + (Finsupp.single e₂ 1 + μ)) c := by
      rw [X, X, mul_assoc, monomial_mul_monomial, one_mul, monomial_mul_monomial, one_mul]
    rw [hmul, lonelyMatchEval_monomial, support_add_single_eq, support_add_single_eq,
      lonelyMatchWeight]
    have hnot : ¬ IsMatching (insert e₁ (insert e₂ μ.support)) := fun hm =>
      hne (hm e₁ (Finset.mem_insert_self _ _) e₂
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) u h₁ h₂)
    rw [ite_eq_right hnot, mul_zero]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

private theorem card_support_le_degree (μ : LonelyVar m →₀ ℕ) :
    μ.support.card ≤ μ.degree := by
  change μ.support.card ≤ μ.sum fun _ k => k
  rw [Finsupp.sum]
  calc μ.support.card = ∑ _e ∈ μ.support, 1 := by simp
    _ ≤ ∑ e ∈ μ.support, μ e := Finset.sum_le_sum fun e he =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp he)

private theorem other_mem_of_mem {e : LonelyVar m} {u : Fin (2 * m + 1)} (hu : u ∈ e.val) :
    hu.other ∈ e.val := by
  have h : hu.other ∈ s(u, hu.other) := Sym2.mem_mk_right _ _
  rwa [Sym2.other_spec hu] at h

private theorem isMatching_insert_iff {S : Finset (LonelyVar m)} (hS : IsMatching S)
    {u : Fin (2 * m + 1)} (hu : u ∉ coveredVerts S) {e : LonelyVar m} (heu : u ∈ e.val) :
    IsMatching (insert e S) ↔ heu.other ∉ coveredVerts S := by
  constructor
  · intro hins hcov
    obtain ⟨e', he', hv'⟩ := mem_coveredVerts.mp hcov
    have heq : e = e' := hins e (Finset.mem_insert_self _ _) e' (Finset.mem_insert_of_mem he')
      heu.other (other_mem_of_mem heu) hv'
    exact hu (mem_coveredVerts.mpr ⟨e', he', heq ▸ heu⟩)
  · intro hnot e₁ h₁ e₂ h₂ w hw₁ hw₂
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · rfl
    · have hw : w = u ∨ w = heu.other := by
        rw [← Sym2.other_spec heu, Sym2.mem_iff] at hw₁
        exact hw₁
      rcases hw with rfl | rfl
      · exact absurd (mem_coveredVerts.mpr ⟨e₂, h₂', hw₂⟩) hu
      · exact absurd (mem_coveredVerts.mpr ⟨e₂, h₂', hw₂⟩) hnot
    · have hw : w = u ∨ w = heu.other := by
        rw [← Sym2.other_spec heu, Sym2.mem_iff] at hw₂
        exact hw₂
      rcases hw with rfl | rfl
      · exact absurd (mem_coveredVerts.mpr ⟨e₁, h₁', hw₁⟩) hu
      · exact absurd (mem_coveredVerts.mpr ⟨e₁, h₁', hw₁⟩) hnot
    · exact hS e₁ h₁' e₂ h₂' w hw₁ hw₂

private theorem other_lonelyEdge {m : ℕ} {u v : Fin (2 * m + 1)} (huv : u ≠ v) :
    (mem_incidentEdges.mp (lonelyEdge_mem_incidentEdges huv)).other = v := by
  have heu : u ∈ (lonelyEdge u v huv).val := mem_incidentEdges.mp (lonelyEdge_mem_incidentEdges huv)
  have h' : s(u, heu.other) = s(u, v) := Sym2.other_spec heu
  exact (Sym2.eq_iff.mp h').elim (fun h1 => h1.2) (fun h2 => absurd h2.1 huv)

private theorem card_extEdges_eq_card_freeVerts {m : ℕ} (u : Fin (2 * m + 1))
    {M : Finset (LonelyVar m)} [DecidablePred fun e => IsMatching (insert e M)]
    (hM : IsMatching M) (hu : u ∉ coveredVerts M) :
    ((incidentEdges m u).filter fun e => IsMatching (insert e M)).card =
      ((Finset.univ \ coveredVerts M).erase u).card := by
  refine Finset.card_bij
    (fun e he => (mem_incidentEdges.mp (Finset.mem_filter.mp he).1).other)
    (fun e he => ?_) (fun e₁ h₁ e₂ h₂ heq => ?_) (fun v hv => ?_)
  · have heinc : u ∈ e.val := mem_incidentEdges.mp (Finset.mem_filter.mp he).1
    have hins : IsMatching (insert e M) := (Finset.mem_filter.mp he).2
    have hv_not : heinc.other ∉ coveredVerts M := (isMatching_insert_iff hM hu heinc).mp hins
    exact Finset.mem_erase.mpr ⟨other_ne_of_mem heinc,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_not⟩⟩
  · have h₁inc : u ∈ e₁.val := mem_incidentEdges.mp (Finset.mem_filter.mp h₁).1
    have h₂inc : u ∈ e₂.val := mem_incidentEdges.mp (Finset.mem_filter.mp h₂).1
    apply Subtype.ext
    rw [← Sym2.other_spec h₁inc, ← Sym2.other_spec h₂inc, heq]
  · have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hv_not : v ∉ coveredVerts M := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
    refine ⟨lonelyEdge u v hvu.symm, Finset.mem_filter.mpr
      ⟨lonelyEdge_mem_incidentEdges hvu.symm, ?_⟩, other_lonelyEdge hvu.symm⟩
    have heu : u ∈ (lonelyEdge u v hvu.symm).val :=
      mem_incidentEdges.mp (lonelyEdge_mem_incidentEdges hvu.symm)
    exact (isMatching_insert_iff hM hu heu).mpr (by rwa [other_lonelyEdge hvu.symm])

private theorem lonelyMatchEval_vertexPoly_mul_monomial (u : Fin (2 * m + 1))
    {μ : LonelyVar m →₀ ℕ} (hdeg : μ.degree + 1 ≤ m) (c : R) :
    lonelyMatchEval m R (lonelyVertexPoly u * monomial μ c) = 0 := by
  classical
  have hmul : lonelyVertexPoly u * monomial μ c =
      monomial μ c - ∑ e ∈ incidentEdges m u, monomial (Finsupp.single e 1 + μ) c := by
    rw [lonelyVertexPoly, sub_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [X, monomial_mul_monomial, one_mul]
  rw [hmul, map_sub, map_sum, lonelyMatchEval_monomial]
  have hsum : ∑ e ∈ incidentEdges m u,
        lonelyMatchEval m R (monomial (Finsupp.single e 1 + μ) c) =
      c * ∑ e ∈ incidentEdges m u, lonelyMatchWeight m R (insert e μ.support) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [lonelyMatchEval_monomial, support_add_single_eq]
  rw [hsum, ← mul_sub]
  suffices h : lonelyMatchWeight m R μ.support -
      ∑ e ∈ incidentEdges m u, lonelyMatchWeight m R (insert e μ.support) = 0 by
    rw [h, mul_zero]
  by_cases hM : IsMatching μ.support
  · by_cases hu : u ∈ coveredVerts μ.support
    · obtain ⟨e₀, he₀, hue₀⟩ := mem_coveredVerts.mp hu
      have hsingle : ∑ e ∈ incidentEdges m u, lonelyMatchWeight m R (insert e μ.support) =
          lonelyMatchWeight m R μ.support := by
        rw [Finset.sum_eq_single e₀]
        · rw [Finset.insert_eq_of_mem he₀]
        · intro e he hne
          rw [lonelyMatchWeight]
          refine ite_eq_right fun hm => hne ?_
          exact hm e (Finset.mem_insert_self _ _) e₀ (Finset.mem_insert_of_mem he₀) u
            (mem_incidentEdges.mp he) hue₀
        · intro hnot; exact absurd (mem_incidentEdges.mpr hue₀) hnot
      rw [hsingle, sub_self]
    · have hcard_lt : μ.support.card < m :=
        lt_of_le_of_lt (card_support_le_degree μ) (by omega)
      let freeVerts : Finset (Fin (2 * m + 1)) := (Finset.univ \ coveredVerts μ.support).erase u
      have hu_sdiff : u ∈ (Finset.univ \ coveredVerts μ.support : Finset (Fin (2 * m + 1))) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
      have hcard_free : freeVerts.card = 2 * (m - μ.support.card) := by
        dsimp only [freeVerts]
        have hcov := card_coveredVerts_of_isMatching hM
        have hsub : coveredVerts μ.support ⊆ Finset.univ := Finset.subset_univ _
        have huniv : (Finset.univ : Finset (Fin (2 * m + 1))).card = 2 * m + 1 := by
          rw [Finset.card_univ, Fintype.card_fin]
        finset_card
      let extEdges : Finset (LonelyVar m) :=
        (incidentEdges m u).filter fun e => IsMatching (insert e μ.support)
      have hcard_ext : extEdges.card = freeVerts.card :=
        card_extEdges_eq_card_freeVerts u hM hu
      have hsum_ext : ∑ e ∈ incidentEdges m u, lonelyMatchWeight m R (insert e μ.support) =
          ∑ e ∈ extEdges, ((2 ^ (m - (μ.support.card + 1)) *
            (m - (μ.support.card + 1)).factorial : ℕ) : R) := by
        rw [← Finset.sum_subset (Finset.filter_subset
          (fun e => IsMatching (insert e μ.support)) (incidentEdges m u))]
        · refine Finset.sum_congr rfl fun e he => ?_
          have heinc : u ∈ e.val := mem_incidentEdges.mp (Finset.mem_filter.mp he).1
          have hins : IsMatching (insert e μ.support) := (Finset.mem_filter.mp he).2
          have hnotmem : e ∉ μ.support := fun hmem =>
            hu (mem_coveredVerts.mpr ⟨e, hmem, heinc⟩)
          rw [lonelyMatchWeight, ite_eq_left hins, Finset.card_insert_of_notMem hnotmem]
        · intro e he hnot
          have hnotm : ¬ IsMatching (insert e μ.support) := fun hm =>
            hnot (Finset.mem_filter.mpr ⟨he, hm⟩)
          rw [lonelyMatchWeight, ite_eq_right hnotm]
      rw [hsum_ext, Finset.sum_const, nsmul_eq_mul, hcard_ext, hcard_free,
        lonelyMatchWeight, ite_eq_left hM]
      have hnat : 2 * (m - μ.support.card) *
          (2 ^ (m - (μ.support.card + 1)) * (m - (μ.support.card + 1)).factorial) =
          2 ^ (m - μ.support.card) * (m - μ.support.card).factorial := by
        set r := m - (μ.support.card + 1)
        have hsub : m - μ.support.card = r + 1 := by omega
        rw [hsub, pow_succ', Nat.factorial_succ]
        ring
      have hcast : ((2 * (m - μ.support.card) : ℕ) : R) *
          ((2 ^ (m - (μ.support.card + 1)) * (m - (μ.support.card + 1)).factorial : ℕ) : R) =
          ((2 ^ (m - μ.support.card) * (m - μ.support.card).factorial : ℕ) : R) := by
        rw [← Nat.cast_mul, hnat]
      rw [hcast, sub_self]
  · have hzero : ∑ e ∈ incidentEdges m u, lonelyMatchWeight m R (insert e μ.support) = 0 :=
      Finset.sum_eq_zero fun e _ => by
        rw [lonelyMatchWeight,
          ite_eq_right fun hm => hM (isMatching_mono hm (Finset.subset_insert _ _))]
    rw [lonelyMatchWeight, ite_eq_right hM, hzero, sub_self]

private theorem lonelyMatchEval_vertexPoly_mul (u : Fin (2 * m + 1))
    {P : MvPolynomial (LonelyVar m) R} (hdeg : P.totalDegree + 1 ≤ m) :
    lonelyMatchEval m R (lonelyVertexPoly u * P) = 0 := by
  classical
  rw [P.as_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hμdeg : μ.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
  exact lonelyMatchEval_vertexPoly_mul_monomial u (by omega) (P.coeff μ)

private theorem not_refutableInDegree_lonelyPolys (hm : 1 ≤ m)
    (hfac : ((2 ^ m * m.factorial : ℕ) : R) ≠ 0) :
    ¬ NS.RefutableInDegree (lonelyPolys m R) m := by
  have : Nontrivial R := ⟨⟨((2 ^ m * m.factorial : ℕ) : R), 0, hfac⟩⟩
  rintro ⟨P, hP, hdeg⟩
  rw [NS.degree_le_iff] at hdeg
  have hzero : lonelyMatchEval m R
      (∑ k : Fin (lonelyPolys m R).length, (lonelyPolys m R).get k * P k) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hPk : P k = 0
    · rw [hPk, mul_zero, map_zero]
    · have hk_deg := hdeg k hPk
      have hmem : (lonelyPolys m R).get k ∈ lonelyPolys m R := List.get_mem _ _
      rcases mem_lonelyPolys.mp hmem with hc | ⟨e, he⟩
      · rcases mem_lonelyConstraints.mp hc with ⟨u, hu⟩ | ⟨e₁, e₂, hne, ⟨u, h₁, h₂⟩, hcf⟩
        · rw [← hu] at hk_deg ⊢
          rw [totalDegree_lonelyVertexPoly_eq_one hm u] at hk_deg
          exact lonelyMatchEval_vertexPoly_mul u (by omega)
        · rw [← hcf]
          exact lonelyMatchEval_conflict_mul hne h₁ h₂ (P k)
      · rw [← he]
        exact lonelyMatchEval_boolAxiom_mul e (P k)
  rw [hP, lonelyMatchEval_one] at hzero
  exact hfac hzero

end NSLowerBound

/-! ### 2. Matching `m + 1` Nullstellensatz degree upper bound over every commutative ring -/

section NSUpperBound

open Algebraic

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Finite sums of polynomials with degree-`≤ d` Nullstellensatz proofs from `F` again have a
degree-`≤ d` Nullstellensatz proof from `F`. -/
theorem NS.exists_isProof_finset_sum {V R κ : Type*} [CommSemiring R]
    {F : List (MvPolynomial V R)} {s : Finset κ} {q : κ → MvPolynomial V R} {d : ℕ}
    (h : ∀ t ∈ s, ∃ P, NS.IsProof F P (q t) ∧ NS.degree F P ≤ d) :
    ∃ P, NS.IsProof F P (∑ t ∈ s, q t) ∧ NS.degree F P ≤ d := by
  classical
  choose P hP hdeg using fun t : s => h t.val t.property
  obtain ⟨Q, hQ, hQd⟩ := NS.exists_isProof_of_sum (F := F)
    (s.attach ×ˢ (Finset.univ : Finset (Fin F.length)))
    (fun p => F.get p.2) (fun p => P p.1 p.2)
    (fun p _ => List.get_mem F p.2)
    (fun p _ hne => (NS.degree_le_iff.mp (hdeg p.1)) p.2 hne)
  refine ⟨Q, ?_, hQd⟩
  rw [Finset.sum_product] at hQ
  exact hQ.trans <| (Finset.sum_congr rfl fun t _ => hP t).trans (Finset.sum_attach s q)

private theorem totalDegree_prod_X_le {V : Type*} (S : Finset V) :
    (∏ e ∈ S, (X e : MvPolynomial V R)).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    rw [Finset.prod_insert he, Finset.card_insert_of_notMem he]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (MvPolynomial.totalDegree_X_le e) ih |>.trans (by omega))

private theorem exists_ns_proof_matching_prod :
    ∀ (r : ℕ) (M : Finset (LonelyVar m)), IsMatching M → m - M.card = r →
      ∃ P, NS.IsProof (lonelyPolys m R) P (∏ e ∈ M, X e) ∧
        NS.degree (lonelyPolys m R) P ≤ m + 1 := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro M hM hr
    obtain ⟨u, hu⟩ := exists_notMem_coveredVerts_of_isMatching hM
    set Mprod : MvPolynomial (LonelyVar m) R := ∏ e ∈ M, X e
    have hid : Mprod = lonelyVertexPoly u * Mprod +
        ∑ e ∈ incidentEdges m u, X e * Mprod := by
      rw [lonelyVertexPoly, sub_mul, one_mul, Finset.sum_mul, sub_add_cancel]
    have h1 : ∃ P, NS.IsProof (lonelyPolys m R) P (lonelyVertexPoly u * Mprod) ∧
        NS.degree (lonelyPolys m R) P ≤ m + 1 := by
      obtain ⟨P, hP, hPd⟩ := NS.exists_isProof_of_sum (F := lonelyPolys m R)
        (s := ({()} : Finset Unit)) (f := fun _ => lonelyVertexPoly u) (g := fun _ => Mprod)
        (fun _ _ => lonelyVertexPoly_mem_lonelyPolys u) (d := m + 1) fun _ _ _ => by
          have hd1 := totalDegree_lonelyVertexPoly_le (m := m) (R := R) u
          have hd2 : Mprod.totalDegree ≤ M.card := totalDegree_prod_X_le (R := R) M
          have hle := card_le_of_isMatching hM
          omega
      exact ⟨P, by simpa using hP, hPd⟩
    have h2 : ∃ P, NS.IsProof (lonelyPolys m R) P (∑ e ∈ incidentEdges m u, X e * Mprod) ∧
        NS.degree (lonelyPolys m R) P ≤ m + 1 := by
      refine NS.exists_isProof_finset_sum fun e he => ?_
      have heu : u ∈ e.val := mem_incidentEdges.mp he
      have hnotmem : e ∉ M := fun hm => hu (mem_coveredVerts.mpr ⟨e, hm, heu⟩)
      by_cases hins : IsMatching (insert e M)
      · have hle_ins := card_le_of_isMatching hins
        have hlt : m - (insert e M).card < r := by
          rw [Finset.card_insert_of_notMem hnotmem] at hle_ins ⊢
          omega
        obtain ⟨P, hP, hPd⟩ := ih (m - (insert e M).card) hlt (insert e M) hins rfl
        exact ⟨P, by simpa [Mprod, Finset.prod_insert hnotmem] using hP, hPd⟩
      · have hcov : heu.other ∈ coveredVerts M := by
          by_contra hnot
          exact hins ((isMatching_insert_iff hM hu heu).mpr hnot)
        obtain ⟨e₀, he₀, hv₀⟩ := mem_coveredVerts.mp hcov
        have hne : e ≠ e₀ := fun heq => hu (mem_coveredVerts.mpr ⟨e₀, he₀, heq ▸ heu⟩)
        have hfac : X e * Mprod = (X e * X e₀) * (∏ e' ∈ M.erase e₀, X e') := by
          dsimp only [Mprod]
          rw [← Finset.mul_prod_erase M (fun e' => (X e' : MvPolynomial (LonelyVar m) R)) he₀,
            mul_assoc]
        obtain ⟨P, hP, hPd⟩ := NS.exists_isProof_of_sum (F := lonelyPolys m R)
          (s := ({()} : Finset Unit)) (f := fun _ => X e * X e₀)
          (g := fun _ => ∏ e' ∈ M.erase e₀, X e')
          (fun _ _ => lonelyConflict_mem_lonelyPolys hne (other_mem_of_mem heu) hv₀) (d := m + 1)
          fun _ _ _ => by
            have hd1 : (X e * X e₀ : MvPolynomial (LonelyVar m) R).totalDegree ≤ 2 :=
              (MvPolynomial.totalDegree_mul _ _).trans
                (Nat.add_le_add (MvPolynomial.totalDegree_X_le e)
                  (MvPolynomial.totalDegree_X_le e₀))
            have hd2 := totalDegree_prod_X_le (R := R) (M.erase e₀)
            have hce : (M.erase e₀).card = M.card - 1 := Finset.card_erase_of_mem he₀
            have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
            have hle := card_le_of_isMatching hM
            omega
        exact ⟨P, by simpa [hfac] using hP, hPd⟩
    obtain ⟨P₁, hP₁, hd₁⟩ := h1
    obtain ⟨P₂, hP₂, hd₂⟩ := h2
    obtain ⟨P, hP, hPd⟩ := NS.exists_isProof_finset_sum (s := ({false, true} : Finset Bool))
      (q := fun b => if b then ∑ e ∈ incidentEdges m u, X e * Mprod
        else lonelyVertexPoly u * Mprod) (d := m + 1) fun b _ => by
      cases b
      · exact ⟨P₁, hP₁, hd₁⟩
      · exact ⟨P₂, hP₂, hd₂⟩
    refine ⟨P, ?_, hPd⟩
    rw [hid]
    simpa [add_comm] using hP

/-- **Degree `m + 1` Nullstellensatz upper bound for `Lonely`** over every commutative ring `R`:
`lonelyPolys m R` has a Nullstellensatz refutation of degree at most `m + 1`. -/
theorem NS.refutableInDegree_lonelyPolys (m : ℕ) (R : Type*) [CommRing R] :
    NS.RefutableInDegree (lonelyPolys m R) (m + 1) := by
  obtain ⟨P, hP, hPd⟩ := exists_ns_proof_matching_prod (m := m) (R := R) m ∅ isMatching_empty
    (by simp)
  exact ⟨P, by simpa using hP, hPd⟩

/-- **Exact tight Nullstellensatz degree characterization of `Lonely_{2m+1}`** (in the
Nullstellensatz degree framework of [BeameEtAl1998, §§2–4]): for `1 ≤ m` and every commutative ring
`R` in which `((2 ^ m * m.factorial : ℕ) : R) ≠ 0` (in particular every `CharZero` ring such as `ℚ`
or `ℤ`), `lonelyPolys m R` has a Nullstellensatz refutation of degree at most `d` if and only if
`m + 1 ≤ d`. -/
theorem NS.refutableInDegree_lonelyPolys_iff {m d : ℕ} {R : Type*} [CommRing R] (hm : 1 ≤ m)
    (hfac : ((2 ^ m * m.factorial : ℕ) : R) ≠ 0) :
    NS.RefutableInDegree (lonelyPolys m R) d ↔ m + 1 ≤ d := by
  constructor
  · intro href
    by_contra hlt
    exact not_refutableInDegree_lonelyPolys hm hfac (href.mono (List.Subset.refl _) (by omega))
  · intro hle
    exact (NS.refutableInDegree_lonelyPolys m R).mono (List.Subset.refl _) hle

end NSUpperBound

end Cslib.Logic.PL
