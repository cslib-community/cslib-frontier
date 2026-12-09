/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.OrderingPrinciple
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordering Principle encodings and Sum-of-Squares / Positivstellensatz definitions

Defines the four algebraic and CNF encodings of the Ordering Principle:

1. **CNF Linear Ordering Principle** (`CNF.linearOrdering n`, extending `CNF.ordering n` with
   totality clauses `x_{i,j} ∨ x_{j,i}` for `i < j`);
2. **Equality-encoded Linear Ordering Principle** (`lopEqs n R`, `lopIneqs n R`) on off-diagonal
   variables `OffDiag n`;
3. **Potechin's Ordering Principle equations** (`potechinOPEqs n R`, CCC 2020 Definition 2.6) on
   `PotechinVar n = OffDiag n ⊕ Fin n` with slack-square equations `g_j - Z_j^2 = 0`;
4. **Irregular Graph Ordering Principles** (`CNF.graphOrdering G` / `GOP(G)` and
   `CNF.graphLinearOrdering G` / `GLOP(G)`) for an arbitrary finite simple graph
   `G : SimpleGraph V`.

Also defines Putinar Sum-of-Squares refutability (`SOS.Psatz.PutinarRefutableInDegree`),
single-non-minimality Positivstellensatz refutability (`SOS.Psatz.SingleNonMinPsatzRefutable`),
and proves scaled pseudo-expectation soundness valid over every strictly ordered commutative ring
`R` (including `ℤ` and non-Archimedean ordered rings).

## Main definitions

* `Cslib.Logic.PL.CNF.orderingTotalClause`, `Cslib.Logic.PL.CNF.linearOrdering`: CNF `LOP_n`.
* `Cslib.Logic.PL.CNF.graphOrdering`, `Cslib.Logic.PL.CNF.graphLinearOrdering`: irregular graph
  ordering CNFs `GOP(G)` and `GLOP(G)`.
* `Cslib.Logic.PL.SOS.Psatz.OffDiag`, `Cslib.Logic.PL.SOS.Psatz.PotechinVar`: variable types for
  `LOP_n^eq` and `OP_n^Pot`.
* `Cslib.Logic.PL.SOS.Psatz.lopEqs`, `Cslib.Logic.PL.SOS.Psatz.lopIneqs`,
  `Cslib.Logic.PL.SOS.Psatz.potechinOPEqs`: algebraic equation/inequality encodings.
* `Cslib.Logic.PL.SOS.Psatz.PutinarRefutableInDegree`,
  `Cslib.Logic.PL.SOS.Psatz.SingleNonMinPsatzRefutable`: Putinar and single-nonmin Psatz
  refutability predicates.

## Main results

* `Cslib.Logic.PL.CNF.not_satisfiable_linearOrdering`: unsatisfiability of `CNF.linearOrdering n`
  for `n ≥ 1`.
* `Cslib.Logic.PL.SOS.Psatz.totalDegree_eq_one_of_mem_cnfIneqs_linearOrdering`: every inequality in
  `cnfIneqs (CNF.linearOrdering n)` (`n ≥ 2`) has total degree `1`.
* `Cslib.Logic.PL.SOS.not_refutableInDegree_of_scaledFunctional`,
  `Cslib.Logic.PL.SOS.Psatz.not_refutable_of_scaledFunctional`: scaled pseudo-expectation soundness
  over any strictly ordered commutative ring.

## References

* [B. Krishnamurthy, *Short proofs for tricky formulas*][Krishnamurthy1985]
* [G. Stålmarck, *Short resolution proofs for a sequence of tricky formulas*][Stalmarck1996]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Finset

/-! ### CNF Linear Ordering Principle (`LOP_n`) and Graph Ordering Principles -/

namespace CNF

/-- Totality clause `x_{i,j} ∨ x_{j,i}` for `i, j : Fin n`. -/
@[expose] def orderingTotalClause {n : ℕ} (i j : Fin n) : Clause (Fin n × Fin n) :=
  [((i, j), true), ((j, i), true)]

/-- The **linear ordering principle** `LOP_n`: `CNF.ordering n` (`GT_n`) augmented with totality
clauses `x_{i,j} ∨ x_{j,i}` for all `i < j`. -/
@[expose] def linearOrdering (n : ℕ) : CNF (Fin n × Fin n) :=
  ordering n ++
    ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => orderingTotalClause i j)

theorem mem_linearOrdering {n : ℕ} {c : Clause (Fin n × Fin n)} :
    c ∈ linearOrdering n ↔
      c ∈ ordering n ∨ ∃ i j : Fin n, i < j ∧ c = orderingTotalClause i j := by
  simp only [linearOrdering, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨i, j, hij, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j, hij, rfl⟩
  · rintro (h | ⟨i, j, hij, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j, hij, rfl⟩

theorem ordering_subset_linearOrdering {n : ℕ} {c : Clause (Fin n × Fin n)}
    (hc : c ∈ ordering n) : c ∈ linearOrdering n :=
  mem_linearOrdering.2 (Or.inl hc)

/-- `CNF.linearOrdering n` is unsatisfiable for every `n ≥ 1`. -/
theorem not_satisfiable_linearOrdering {n : ℕ} (hn : 1 ≤ n) : ¬ (linearOrdering n).Satisfiable := by
  rintro ⟨σ, hσ⟩
  apply not_satisfiable_ordering hn
  refine ⟨σ, (eval_eq_true_iff σ (ordering n)).2 fun c hc => ?_⟩
  exact (eval_eq_true_iff σ (linearOrdering n)).1 hσ c (ordering_subset_linearOrdering hc)

/-- Graphical no-minimum clause `⋁_{i ∈ N_G(j)} x_{i,j}` for a finite simple graph `G`. -/
@[expose] noncomputable def graphNoMinClause {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) : Clause (V × V) :=
  (G.neighborFinset j).toList.map fun i => ((i, j), true)

/-- Asymmetry clause `¬x_{i,j} ∨ ¬x_{j,i}` on `V × V`. -/
@[expose] def graphAsymClause {V : Type*} (i j : V) : Clause (V × V) :=
  [((i, j), false), ((j, i), false)]

/-- Totality clause `x_{i,j} ∨ x_{j,i}` on `V × V`. -/
@[expose] def graphTotalClause {V : Type*} (i j : V) : Clause (V × V) :=
  [((i, j), true), ((j, i), true)]

/-- Transitivity clause `¬x_{i,j} ∨ ¬x_{j,k} ∨ x_{i,k}` on `V × V`. -/
@[expose] def graphTransClause {V : Type*} (i j k : V) : Clause (V × V) :=
  [((i, j), false), ((j, k), false), ((i, k), true)]

/-- The **Graph Ordering Principle** `GOP(G)` for an arbitrary finite simple graph `G`:
graphical no-minimum clauses `⋁_{i ∈ N_G(j)} x_{i,j}` together with asymmetry and transitivity on
all distinct pairs/triples of `V`. -/
@[expose] noncomputable def graphOrdering {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : CNF (V × V) :=
  (Finset.univ : Finset V).toList.map (graphNoMinClause G) ++
    ((Finset.univ : Finset V).toList.flatMap fun i =>
      ((Finset.univ : Finset V).toList.filter (· ≠ i)).map fun j => graphAsymClause i j) ++
    ((Finset.univ : Finset V).toList.flatMap fun i =>
      ((Finset.univ : Finset V).toList.filter (· ≠ i)).flatMap fun j =>
        ((Finset.univ : Finset V).toList.filter (fun k => k ≠ i ∧ k ≠ j)).map fun k =>
          graphTransClause i j k)

/-- The **Graph Linear Ordering Principle** `GLOP(G)`: `GOP(G)` augmented with totality clauses
`x_{i,j} ∨ x_{j,i}` for all `i ≠ j`. -/
@[expose] noncomputable def graphLinearOrdering {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : CNF (V × V) :=
  graphOrdering G ++
    ((Finset.univ : Finset V).toList.flatMap fun i =>
      ((Finset.univ : Finset V).toList.filter (· ≠ i)).map fun j => graphTotalClause i j)

theorem mem_graphOrdering {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Clause (V × V)} :
    c ∈ graphOrdering G ↔
      (∃ j : V, c = graphNoMinClause G j) ∨
      (∃ i j : V, i ≠ j ∧ c = graphAsymClause i j) ∨
      (∃ i j k : V, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ c = graphTransClause i j k) := by
  simp only [graphOrdering, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ((⟨j, rfl⟩ | ⟨i, j, hji, rfl⟩) | ⟨i, j, hji, k, ⟨hki, hkj⟩, rfl⟩)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨i, j, hji.symm, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, j, k, hji.symm, hkj.symm, hki.symm, rfl⟩)
  · rintro (⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩)
    · exact Or.inl (Or.inl ⟨j, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, j, hij.symm, rfl⟩)
    · exact Or.inr ⟨i, j, hij.symm, k, ⟨hik.symm, hjk.symm⟩, rfl⟩

theorem mem_graphLinearOrdering {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Clause (V × V)} :
    c ∈ graphLinearOrdering G ↔
      c ∈ graphOrdering G ∨ ∃ i j : V, i ≠ j ∧ c = graphTotalClause i j := by
  simp only [graphLinearOrdering, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨i, j, hji, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j, hji.symm, rfl⟩
  · rintro (h | ⟨i, j, hij, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j, hij.symm, rfl⟩

theorem graphOrdering_subset_graphLinearOrdering {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Clause (V × V)}
    (hc : c ∈ graphOrdering G) : c ∈ graphLinearOrdering G :=
  (mem_graphLinearOrdering G).2 (Or.inl hc)

end CNF

/-! ### Scaled pseudo-expectation soundness over arbitrary strictly ordered commutative rings -/

namespace SOS

/-- **Scaled pseudo-expectation soundness for equation-only SoS**: over any strictly ordered
commutative ring `R`, an `R`-linear functional `L` with `L 1 > 0` that vanishes on degree-`≤ d`
multiples of `F` and is nonnegative on degree-`≤ d` squares rules out degree-`d` SoS refutations. -/
theorem not_refutableInDegree_of_scaledFunctional {σ R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {F : List (MvPolynomial σ R)} {d : ℕ}
    (L : MvPolynomial σ R →ₗ[R] R) (h1 : 0 < L 1)
    (hsq : ∀ s : MvPolynomial σ R, 2 * s.totalDegree ≤ d → 0 ≤ L (s ^ 2))
    (hF : ∀ f ∈ F, ∀ q : MvPolynomial σ R, (q * f).totalDegree ≤ d → L (q * f) = 0) :
    ¬ RefutableInDegree F d := fun href => by
  obtain ⟨r⟩ := refutableInDegree_iff.1 href
  have h := congrArg L r.eq
  rw [map_add, map_sum, map_list_sum, List.map_map, map_neg,
    Finset.sum_eq_zero fun i _ => hF _ (List.get_mem F i) _ (r.totalDegree_mul_le i),
    zero_add] at h
  have h2 : 0 ≤ (r.squares.map (L ∘ fun p => C p.1 * p.2 ^ 2)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      rw [Function.comp_apply, C_mul', map_smul, smul_eq_mul]
      exact mul_nonneg (r.weight_nonneg p hp) (hsq _ (r.two_mul_totalDegree_le p hp))
  linarith

namespace Psatz

/-! ### Putinar and restricted-summand Positivstellensatz refutability -/

/-- A **Putinar Sum-of-Squares refutation of degree at most `d`**: a Positivstellensatz refutation
whose summands each multiply at most one inequality factor (`|t.factors| ≤ 1`). -/
@[expose] def PutinarRefutableInDegree {σ R : Type*} [CommRing R] [LinearOrder R]
    (I E : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∃ r : Refutation I E d, ∀ t ∈ r.summands, t.factors.card ≤ 1

theorem PutinarRefutableInDegree.psatz {σ R : Type*} [CommRing R] [LinearOrder R]
    {I E : Set (MvPolynomial σ R)} {d : ℕ} (h : PutinarRefutableInDegree I E d) :
    RefutableInDegree I E d :=
  let ⟨r, _⟩ := h; r.refutableInDegree

theorem PutinarRefutableInDegree.mono {σ R : Type*} [CommRing R] [LinearOrder R]
    {I I' E E' : Set (MvPolynomial σ R)} {d d' : ℕ}
    (h : PutinarRefutableInDegree I E d) (hI : I ⊆ I') (hE : E ⊆ E') (hd : d ≤ d') :
    PutinarRefutableInDegree I' E' d' :=
  let ⟨r, hr⟩ := h
  ⟨{ r with
    eqTerm_mem := fun p hp => hE (r.eqTerm_mem p hp)
    totalDegree_eqTerm_le := fun p hp => (r.totalDegree_eqTerm_le p hp).trans hd
    factors_subset := fun t ht => (r.factors_subset t ht).trans hI
    degree_le := fun t ht => (r.degree_le t ht).trans hd }, hr⟩

/-- **Scaled pseudo-expectation soundness for Positivstellensatz and restricted fragments**
(Putinar, single-nonmin, full Krivine–Stengle) over any strictly ordered commutative ring `R`. -/
theorem not_refutable_of_scaledFunctional {σ R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {I E : Set (MvPolynomial σ R)} {d : ℕ}
    {P : Summand σ R → Prop}
    (L : MvPolynomial σ R →ₗ[R] R) (h1 : 0 < L 1)
    (hE : ∀ g ∈ E, ∀ q : MvPolynomial σ R, (q * g).totalDegree ≤ d → L (q * g) = 0)
    (hS : ∀ t : Summand σ R, P t → ↑t.factors ⊆ I → 0 ≤ t.weight → t.degree ≤ d →
      0 ≤ L (t.base ^ 2 * ∏ f ∈ t.factors, f)) :
    ¬ ∃ r : Refutation I E d, ∀ t ∈ r.summands, P t := by
  rintro ⟨r, hP⟩
  have h := congrArg L r.eq
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg] at h
  dsimp only [Function.comp_def] at h
  rw [List.sum_eq_zero (List.forall_mem_map.2 fun p hp =>
      hE _ (r.eqTerm_mem p hp) _ (r.totalDegree_eqTerm_le p hp)),
    zero_add] at h
  have h2 : 0 ≤ (r.summands.map fun t => L t.toPoly).sum :=
    List.sum_nonneg <| List.forall_mem_map.2 fun t ht => by
      rw [Summand.toPoly_def, mul_assoc, C_mul', map_smul, smul_eq_mul]
      exact mul_nonneg (r.weight_nonneg t ht)
        (hS t (hP t ht) (r.factors_subset t ht) (r.weight_nonneg t ht) (r.degree_le t ht))
  linarith

/-! ### Off-diagonal variables, `LOP_n^eq`, and Potechin's `OP_n^Pot` (CCC 2020 Def. 2.6) -/

/-- Off-diagonal ordered pairs `(i, j)` with `i ≠ j` on `Fin n`. -/
abbrev OffDiag (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- Variables of Potechin's Ordering Principle equations `OP_n^Pot` (CCC 2020 Definition 2.6):
off-diagonal order variables `X_{i,j}` (`i ≠ j`) and non-minimality slack variables `Z_j`. -/
abbrev PotechinVar (n : ℕ) : Type := OffDiag n ⊕ Fin n

/-- Rank polynomial `r_j(X) = ∑_{i ≠ j} X_{i,j}` on off-diagonal variables `OffDiag n`. -/
@[expose] noncomputable def lopRankPoly (n : ℕ) (R : Type*) [CommRing R] (j : Fin n) :
    MvPolynomial (OffDiag n) R :=
  ∑ u ∈ (Finset.univ : Finset (OffDiag n)).filter (fun u => u.val.2 = j), X u

/-- Non-minimality polynomial `g_j(X) = r_j(X) - 1` on off-diagonal variables `OffDiag n`. -/
@[expose] noncomputable def lopNoMinPoly (n : ℕ) (R : Type*) [CommRing R] (j : Fin n) :
    MvPolynomial (OffDiag n) R :=
  lopRankPoly n R j - 1

/-- Totality/antisymmetry equation polynomial `X_{i,j} + X_{j,i} - 1` on `OffDiag n`. -/
@[expose] noncomputable def lopTotalPoly {n : ℕ} (R : Type*) [CommRing R]
    {i j : Fin n} (hij : i ≠ j) : MvPolynomial (OffDiag n) R :=
  X ⟨(i, j), hij⟩ + X ⟨(j, i), hij.symm⟩ - 1

/-- Transitivity equation polynomial `X_{i,j} X_{j,k} (1 - X_{i,k})` on `OffDiag n`. -/
@[expose] noncomputable def lopTransPoly {n : ℕ} (R : Type*) [CommRing R]
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : MvPolynomial (OffDiag n) R :=
  X ⟨(i, j), hij⟩ * X ⟨(j, k), hjk⟩ * (1 - X ⟨(i, k), hik⟩)

/-- Equations `E_LOP(n)` of the equality-encoded Linear Ordering Principle `LOP_n^eq`:
Boolean (`X_u^2 - X_u`), totality/antisymmetry (`X_{i,j} + X_{j,i} - 1`), and transitivity
(`X_{i,j} X_{j,k} (1 - X_{i,k})`). -/
@[expose] noncomputable def lopEqs (n : ℕ) (R : Type*) [CommRing R] :
    Set (MvPolynomial (OffDiag n) R) :=
  {g | (∃ u : OffDiag n, g = X u ^ 2 - X u) ∨
       (∃ (i j : Fin n) (hij : i < j), g = lopTotalPoly R hij.ne) ∨
       (∃ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
         g = lopTransPoly R hij hjk hik)}

/-- Inequalities `I_LOP(n) = {g_j | j : Fin n}` of `LOP_n^eq`. -/
@[expose] noncomputable def lopIneqs (n : ℕ) (R : Type*) [CommRing R] :
    Set (MvPolynomial (OffDiag n) R) :=
  Set.range (lopNoMinPoly n R)

theorem lopTotalPoly_symm {n : ℕ} (R : Type*) [CommRing R] {i j : Fin n} (hij : i ≠ j) :
    lopTotalPoly R hij = lopTotalPoly R hij.symm := by
  unfold lopTotalPoly
  ring

theorem lopTotalPoly_mem_lopEqs {n : ℕ} (R : Type*) [CommRing R] {i j : Fin n} (hij : i ≠ j) :
    lopTotalPoly R hij ∈ lopEqs n R := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inr (Or.inl ⟨i, j, h, rfl⟩)
  · rw [lopTotalPoly_symm R hij]
    exact Or.inr (Or.inl ⟨j, i, h, rfl⟩)

/-- **Potechin's Ordering Principle equations `OP_n^Pot`** (CCC 2020 Definition 2.6):
Boolean equations `X_{i,j}^2 - X_{i,j}`, totality/antisymmetry `X_{i,j} + X_{j,i} - 1` (`i < j`),
transitivity `X_{i,j} X_{j,k} (1 - X_{i,k})`, and slack-square non-minimality equations
`∑_{i ≠ j} X_{i,j} - 1 - Z_j^2`. -/
@[expose] noncomputable def potechinOPEqs (n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (PotechinVar n) R) :=
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (· ≠ i)).filterMap fun j =>
      if h : i ≠ j then some (X (Sum.inl ⟨(i, j), h⟩) ^ 2 - X (Sum.inl ⟨(i, j), h⟩)) else none) ++
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i < ·)).filterMap fun j =>
      if h : i ≠ j then some (rename Sum.inl (lopTotalPoly R h)) else none) ++
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (· ≠ i)).flatMap fun j =>
      ((List.finRange n).filter (fun k => k ≠ i ∧ k ≠ j)).filterMap fun k =>
        if h : i ≠ j ∧ j ≠ k ∧ i ≠ k then
          let ⟨hij, hjk, hik⟩ := h
          some (rename Sum.inl (lopTransPoly R hij hjk hik))
        else none) ++
  ((List.finRange n).map fun j => rename Sum.inl (lopNoMinPoly n R j) - X (Sum.inr j) ^ 2)

theorem mem_potechinOPEqs {n : ℕ} {R : Type*} [CommRing R] {g : MvPolynomial (PotechinVar n) R} :
    g ∈ potechinOPEqs n R ↔
      (∃ u : OffDiag n, g = X (Sum.inl u) ^ 2 - X (Sum.inl u)) ∨
      (∃ (i j : Fin n) (hij : i < j), g = rename Sum.inl (lopTotalPoly R hij.ne)) ∨
      (∃ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        g = rename Sum.inl (lopTransPoly R hij hjk hik)) ∨
      (∃ j : Fin n, g = rename Sum.inl (lopNoMinPoly n R j) - X (Sum.inr j) ^ 2) := by
  simp only [potechinOPEqs, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro (((⟨i, j, hji, h⟩ | ⟨i, j, hij, h⟩) | ⟨i, j, hji, k, ⟨hki, hkj⟩, h⟩) | ⟨j, rfl⟩)
    · split_ifs at h with hij
      exact Or.inl ⟨⟨(i, j), hij⟩, (Option.some.inj h).symm⟩
    · split_ifs at h with hne
      exact Or.inr (Or.inl ⟨i, j, hij, (Option.some.inj h).symm⟩)
    · split_ifs at h with h3
      exact Or.inr (Or.inr (Or.inl ⟨i, j, k, h3.1, h3.2.1, h3.2.2, (Option.some.inj h).symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))
  · rintro (⟨⟨⟨i, j⟩, hij⟩, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩ | ⟨j, rfl⟩)
    · left; left; left
      exact ⟨i, j, hij.symm, by rw [dite_eq_left hij]⟩
    · left; left; right
      exact ⟨i, j, hij, by rw [dite_eq_left hij.ne]⟩
    · left; right
      exact ⟨i, j, hij.symm, k, ⟨hik.symm, hjk.symm⟩, by rw [dite_eq_left ⟨hij, hjk, hik⟩]⟩
    · right
      exact ⟨j, rfl⟩

/-! ### Clause polynomials and degree `1` characterization for `CNF.linearOrdering n` -/

/-- No-minimum polynomial `∑_{i ≠ j} X_{i,j} - 1` on `Fin n × Fin n`. -/
@[expose] noncomputable def orderingNoMinPoly (n : ℕ) (R : Type*) [CommRing R] (j : Fin n) :
    MvPolynomial (Fin n × Fin n) R :=
  (∑ i ∈ Finset.univ.erase j, X (i, j)) - 1

theorem rename_val_lopRankPoly {n : ℕ} {R : Type*} [CommRing R] (j : Fin n) :
    rename Subtype.val (lopRankPoly n R j) = ∑ i ∈ Finset.univ.erase j, X (i, j) := by
  unfold lopRankPoly
  rw [map_sum]
  refine Finset.sum_bij (fun u _ => u.val.1) ?_ ?_ ?_ ?_
  · intro u hu
    have h2 : u.val.2 = j := (Finset.mem_filter.mp hu).2
    exact Finset.mem_erase.mpr ⟨h2 ▸ u.property, Finset.mem_univ _⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 : u₁.val.2 = j := (Finset.mem_filter.mp hu₁).2
    have h2 : u₂.val.2 = j := (Finset.mem_filter.mp hu₂).2
    exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
  · intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    exact ⟨⟨(i, j), hij⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro u hu
    have h2 : u.val.2 = j := (Finset.mem_filter.mp hu).2
    rw [rename_X]
    congr 1
    exact Prod.ext rfl h2

theorem rename_val_lopNoMinPoly {n : ℕ} {R : Type*} [CommRing R] (j : Fin n) :
    rename Subtype.val (lopNoMinPoly n R j) = orderingNoMinPoly n R j := by
  unfold lopNoMinPoly orderingNoMinPoly
  rw [map_sub, map_one, rename_val_lopRankPoly]

theorem toPoly_toIneq_orderingNoMinClause {n : ℕ} {R : Type*} [CommRing R] (j : Fin n) :
    ((CNF.orderingNoMinClause n j).toIneq.toPoly : MvPolynomial (Fin n × Fin n) R) =
      orderingNoMinPoly n R j := by
  have hfin : (CNF.orderingNoMinClause n j).toFinset =
      (Finset.univ.erase j).image fun i => ((i, j), true) := by
    ext ⟨⟨a, b⟩, pol⟩
    simp only [CNF.orderingNoMinClause, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
  have hinj : Function.Injective (fun i : Fin n => ((i, j), true)) :=
    fun _ _ h => congrArg (fun l => l.1.1) h
  rw [Clause.toPoly_toIneq, hfin, Finset.sum_image fun _ _ _ _ h => hinj h]
  simp [orderingNoMinPoly]

theorem toPoly_toIneq_orderingAsymClause {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin n} (hij : i ≠ j) :
    ((CNF.orderingAsymClause i j).toIneq.toPoly : MvPolynomial (Fin n × Fin n) R) =
      1 - X (i, j) - X (j, i) := by
  have hne : ((i, j), false) ≠ ((j, i), false) := fun h => hij (congrArg (fun l => l.1.1) h)
  rw [Clause.toPoly_toIneq]
  have hfin : (CNF.orderingAsymClause i j).toFinset = {((i, j), false), ((j, i), false)} := by
    simp [CNF.orderingAsymClause]
  rw [hfin, Finset.sum_pair hne]
  simp only [Bool.cond_false]
  ring

theorem toPoly_toIneq_orderingTotalClause {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin n} (hij : i ≠ j) :
    ((CNF.orderingTotalClause i j).toIneq.toPoly : MvPolynomial (Fin n × Fin n) R) =
      X (i, j) + X (j, i) - 1 := by
  have hne : ((i, j), true) ≠ ((j, i), true) := fun h => hij (congrArg (fun l => l.1.1) h)
  rw [Clause.toPoly_toIneq]
  have hfin : (CNF.orderingTotalClause i j).toFinset = {((i, j), true), ((j, i), true)} := by
    simp [CNF.orderingTotalClause]
  rw [hfin, Finset.sum_pair hne]
  simp only [Bool.cond_true]

theorem toPoly_toIneq_orderingTransClause {n : ℕ} {R : Type*} [CommRing R]
    {i j k : Fin n} (hij : i ≠ j) :
    ((CNF.orderingTransClause i j k).toIneq.toPoly : MvPolynomial (Fin n × Fin n) R) =
      1 - X (i, j) - X (j, k) + X (i, k) := by
  have h12 : ((i, j), false) ≠ ((j, k), false) := fun h => hij (congrArg (fun l => l.1.1) h)
  have h13 : ((i, j), false) ≠ ((i, k), true) := by simp
  have h23 : ((j, k), false) ≠ ((i, k), true) := by simp
  rw [Clause.toPoly_toIneq]
  have hfin : (CNF.orderingTransClause i j k).toFinset =
      {((i, j), false), ((j, k), false), ((i, k), true)} := by
    simp [CNF.orderingTransClause]
  rw [hfin, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  simp only [Bool.cond_false, Bool.cond_true]
  ring

private theorem one_le_totalDegree_of_coeff_single_ne_zero {V R : Type*} [CommRing R]
    {p : MvPolynomial V R} {v : V} (hv : p.coeff (Finsupp.single v 1) ≠ 0) :
    1 ≤ p.totalDegree := by
  have hmem : Finsupp.single v 1 ∈ p.support := mem_support_iff.mpr hv
  simpa using le_totalDegree hmem

/-- Every inequality polynomial in `cnfIneqs (CNF.linearOrdering n)` (`n ≥ 2`) has total degree
exactly `1` over any nontrivial commutative ring `R`. -/
theorem totalDegree_eq_one_of_mem_cnfIneqs_linearOrdering {n : ℕ} {R : Type*} [CommRing R]
    [Nontrivial R] (hn : 2 ≤ n) {f : MvPolynomial (Fin n × Fin n) R}
    (hf : f ∈ cnfIneqs (CNF.linearOrdering n)) : f.totalDegree = 1 := by
  refine (forall_mem_cnfIneqs_iff (R := R) (φ := CNF.linearOrdering n)
    (p := fun g => g.totalDegree = 1)).2 ⟨?_, ?_, ?_⟩ f hf
  · intro c hc
    refine le_antisymm (Ineq.totalDegree_toPoly_le _) ?_
    rcases CNF.mem_linearOrdering.1 hc with hc_ord | ⟨i, j, hij, rfl⟩
    · rcases CNF.mem_ordering.1 hc_ord with
        ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩
      · rw [toPoly_toIneq_orderingNoMinClause]
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, i ≠ j := by
          by_contra hall; push Not at hall
          have hsub : Subsingleton (Fin n) := ⟨fun a b => (hall a).trans (hall b).symm⟩
          have hle := Fintype.card_le_one_iff_subsingleton.2 hsub
          rw [Fintype.card_fin] at hle; omega
        refine one_le_totalDegree_of_coeff_single_ne_zero (v := (i₀, j)) ?_
        unfold orderingNoMinPoly
        rw [AddMonoidAlgebra.coeff_sub_apply, coeff_sum, coeff_one,
          ite_eq_right (Finsupp.single_ne_zero.2 Nat.one_ne_zero).symm, sub_zero,
          Finset.sum_eq_single i₀]
        · simp [coeff_X]
        · intro i _ hne
          have hs : Finsupp.single (i, j) 1 ≠ Finsupp.single (i₀, j) 1 := fun h => by
            have := congrArg (fun g => g (i, j)) h; simp [hne] at this
          rw [coeff_X, ite_eq_right hs]
        · intro hnot; exact absurd (Finset.mem_erase.2 ⟨hi₀, Finset.mem_univ _⟩) hnot
      · rw [toPoly_toIneq_orderingAsymClause hij.ne]
        refine one_le_totalDegree_of_coeff_single_ne_zero (v := (i, j)) ?_
        have h0 : (0 : Fin n × Fin n →₀ ℕ) ≠ Finsupp.single (i, j) 1 :=
          (Finsupp.single_ne_zero.2 Nat.one_ne_zero).symm
        have hswap : Finsupp.single (j, i) 1 ≠ Finsupp.single (i, j) 1 := fun h => by
          have := congrArg (fun g => g (j, i)) h; simp [hij.ne] at this
        simp [coeff_one, coeff_X, ite_eq_right h0, ite_eq_right hswap]
      · rw [toPoly_toIneq_orderingTransClause hij]
        refine one_le_totalDegree_of_coeff_single_ne_zero (v := (i, k)) ?_
        have h0 : (0 : Fin n × Fin n →₀ ℕ) ≠ Finsupp.single (i, k) 1 :=
          (Finsupp.single_ne_zero.2 Nat.one_ne_zero).symm
        have h1 : Finsupp.single (i, j) 1 ≠ Finsupp.single (i, k) 1 := fun h => by
          have := congrArg (fun g => g (i, j)) h; simp [hjk] at this
        have h2 : Finsupp.single (j, k) 1 ≠ Finsupp.single (i, k) 1 := fun h => by
          have := congrArg (fun g => g (j, k)) h; simp [hij] at this
        simp [coeff_one, coeff_X, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
    · rw [toPoly_toIneq_orderingTotalClause hij.ne]
      refine one_le_totalDegree_of_coeff_single_ne_zero (v := (i, j)) ?_
      have h0 : (0 : Fin n × Fin n →₀ ℕ) ≠ Finsupp.single (i, j) 1 :=
        (Finsupp.single_ne_zero.2 Nat.one_ne_zero).symm
      have hswap : Finsupp.single (j, i) 1 ≠ Finsupp.single (i, j) 1 := fun h => by
        have := congrArg (fun g => g (j, i)) h; simp [hij.ne] at this
      simp [coeff_one, coeff_X, ite_eq_right h0, ite_eq_right hswap]
  · intro v
    exact totalDegree_X v
  · intro v
    refine le_antisymm ?_ ?_
    · rw [← Ineq.toPoly_leOne (R := R) v]
      exact Ineq.totalDegree_toPoly_le _
    · refine one_le_totalDegree_of_coeff_single_ne_zero (v := v) ?_
      have h0 : (0 : Fin n × Fin n →₀ ℕ) ≠ Finsupp.single v 1 :=
        (Finsupp.single_ne_zero.2 Nat.one_ne_zero).symm
      simp [coeff_one, coeff_X, ite_eq_right h0]

/-! ### Graphical ordering polynomials and single-nonmin Positivstellensatz -/

/-- Graphical non-minimality polynomial `g_j^G(X) = ∑_{i ∈ N_G(j)} X_{i,j} - 1` on `V × V`. -/
@[expose] noncomputable def graphNoMinPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] (j : V) :
    MvPolynomial (V × V) R :=
  (∑ i ∈ G.neighborFinset j, X (i, j)) - 1

theorem toPoly_toIneq_graphNoMinClause {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    ((CNF.graphNoMinClause G j).toIneq.toPoly : MvPolynomial (V × V) R) =
      graphNoMinPoly G R j := by
  have hfin : (CNF.graphNoMinClause G j).toFinset =
      (G.neighborFinset j).image fun i => ((i, j), true) := by
    ext ⟨⟨a, b⟩, pol⟩
    simp only [CNF.graphNoMinClause, List.mem_toFinset, List.mem_map, Finset.mem_toList,
      Finset.mem_image]
  have hinj : Function.Injective (fun i : V => ((i, j), true)) :=
    fun _ _ h => congrArg (fun l => l.1.1) h
  rw [Clause.toPoly_toIneq, hfin, Finset.sum_image fun _ _ _ _ h => hinj h]
  simp [graphNoMinPoly]

theorem toPoly_toIneq_graphAsymClause {V R : Type*} [DecidableEq V] [CommRing R]
    {i j : V} (hij : i ≠ j) :
    ((CNF.graphAsymClause i j).toIneq.toPoly : MvPolynomial (V × V) R) =
      1 - X (i, j) - X (j, i) := by
  have hne : ((i, j), false) ≠ ((j, i), false) := fun h => hij (congrArg (fun l => l.1.1) h)
  rw [Clause.toPoly_toIneq]
  have hfin : (CNF.graphAsymClause i j).toFinset = {((i, j), false), ((j, i), false)} := by
    simp [CNF.graphAsymClause]
  rw [hfin, Finset.sum_pair hne]
  simp only [Bool.cond_false]
  ring

theorem toPoly_toIneq_graphTotalClause {V R : Type*} [DecidableEq V] [CommRing R]
    {i j : V} (hij : i ≠ j) :
    ((CNF.graphTotalClause i j).toIneq.toPoly : MvPolynomial (V × V) R) =
      X (i, j) + X (j, i) - 1 := by
  have hne : ((i, j), true) ≠ ((j, i), true) := fun h => hij (congrArg (fun l => l.1.1) h)
  rw [Clause.toPoly_toIneq]
  have hfin : (CNF.graphTotalClause i j).toFinset = {((i, j), true), ((j, i), true)} := by
    simp [CNF.graphTotalClause]
  rw [hfin, Finset.sum_pair hne]
  simp only [Bool.cond_true]

theorem toPoly_toIneq_graphTransClause {V R : Type*} [DecidableEq V] [CommRing R]
    {i j k : V} (hij : i ≠ j) :
    ((CNF.graphTransClause i j k).toIneq.toPoly : MvPolynomial (V × V) R) =
      1 - X (i, j) - X (j, k) + X (i, k) := by
  have h12 : ((i, j), false) ≠ ((j, k), false) := fun h => hij (congrArg (fun l => l.1.1) h)
  have h13 : ((i, j), false) ≠ ((i, k), true) := by simp
  have h23 : ((j, k), false) ≠ ((i, k), true) := by simp
  rw [Clause.toPoly_toIneq]
  have hfin : (CNF.graphTransClause i j k).toFinset =
      {((i, j), false), ((j, k), false), ((i, k), true)} := by
    simp [CNF.graphTransClause]
  rw [hfin, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  simp only [Bool.cond_false, Bool.cond_true]
  ring

/-- A **single-non-minimality Positivstellensatz refutation** of a graphical ordering CNF `φ` on
`G`: a degree-`d` Positivstellensatz refutation whose summands each contain at most one graphical
non-minimality inequality `g_j^G` (while permitting arbitrary products of box, asymmetry, totality,
and transitivity inequalities alongside it). Every Putinar refutation is a special case. -/
@[expose] def SingleNonMinPsatzRefutable {V : Type*} (R : Type*) [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : CNF (V × V)) (d : ℕ) : Prop :=
  ∃ r : Refutation (cnfIneqs φ : Set (MvPolynomial (V × V) R)) (booleanAxioms (V × V) R) d,
    ∀ t ∈ r.summands,
      (t.factors.filter fun f => ∃ j : V, f = graphNoMinPoly G R j).card ≤ 1

theorem SingleNonMinPsatzRefutable.of_putinar {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ : CNF (V × V)} {d : ℕ}
    (h : PutinarRefutableInDegree (cnfIneqs φ : Set (MvPolynomial (V × V) R))
      (booleanAxioms (V × V) R) d) :
    SingleNonMinPsatzRefutable R G φ d := by
  classical
  obtain ⟨r, hr⟩ := h
  exact ⟨r, fun t ht => (Finset.card_filter_le _ _).trans (hr t ht)⟩

theorem SingleNonMinPsatzRefutable.mono_cnf {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ ψ : CNF (V × V)} {d : ℕ} (hsub : ∀ c ∈ φ, c ∈ ψ)
    (h : SingleNonMinPsatzRefutable R G φ d) :
    SingleNonMinPsatzRefutable R G ψ d := by
  obtain ⟨r, hr⟩ := h
  have hI : (cnfIneqs φ : Set (MvPolynomial (V × V) R)) ⊆ cnfIneqs ψ :=
    (forall_mem_cnfIneqs_iff (R := R) (φ := φ) (p := fun f => f ∈ cnfIneqs ψ)).2
      ⟨fun c hc => toPoly_mem_cnfIneqs (hsub c hc), fun v => X_mem_cnfIneqs ψ v,
        fun v => one_sub_X_mem_cnfIneqs ψ v⟩
  exact ⟨{ r with factors_subset := fun t ht => (r.factors_subset t ht).trans hI }, hr⟩

end Psatz

end SOS

end Cslib.Logic.PL
