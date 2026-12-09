/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Combination
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Resolution
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Induction-principle degree separation between Nullstellensatz, PC, and Resolution

The propositional induction principle `IND_n` (`Cslib.Logic.PL.indCNF`) on `n ≥ 1` Boolean
variables `x_0, …, x_{n - 1}` asserts `x_0`, `x_i → x_{i + 1}` for `0 ≤ i < n - 1`, and
`¬x_{n - 1}`. In the Boolean polynomial encoding (`Cslib.Logic.PL.indPolys`), its clause
polynomials are `1 - X 0`, `X i * (1 - X (i + 1))`, and `X (n - 1)`, together with the Boolean
axioms `X v ^ 2 - X v`.

This module establishes the sharp degree separation between static Nullstellensatz proofs and
dynamic algebraic/propositional proof systems on `IND_n`
([CleggEdmondsImpagliazzo1996], [BussPitassi1998]):

1. **Resolution upper bounds:** `indCNF n` has a resolution refutation simultaneously of width
   at most `2` and length at most `2 * n + 1` (`Cslib.Logic.PL.exists_resolution_refutation_indCNF`,
   `Cslib.Logic.PL.resolution_refutableInWidth_indCNF`,
   `Cslib.Logic.PL.resolution_refutableInSize_indCNF`).
2. **Polynomial Calculus and PCR upper bounds:** over every commutative ring `R`, `indPolys n R`
   has a Polynomial Calculus refutation simultaneously of degree at most `2` and monomial size at
   most `4 * n` (`Cslib.Logic.PL.exists_pc_refutation_indPolys`,
   `Cslib.Logic.PL.pc_refutableInDegree_indPolys`, `Cslib.Logic.PL.pc_refutableInSize_indPolys`),
   and `(indCNF n).toPCRPolys R` has a PCR refutation of degree at most `3`
   (`Cslib.Logic.PL.pcr_refutableInDegree_indCNF`).
3. **Exact Nullstellensatz degree characterization:** over every nontrivial commutative ring `R`
   (of any characteristic, including non-domains), `indPolys n R` is Nullstellensatz-refutable in
   degree `d` if and only if `n < 2 ^ d` (`Cslib.Logic.PL.ns_refutableInDegree_indPolys_iff`), so
   the exact minimum Nullstellensatz refutation degree is `Nat.log 2 n + 1`
   (`Cslib.Logic.PL.log_two_succ_le_of_ns_refutableInDegree_indPolys`,
   `Cslib.Logic.PL.ns_refutableInDegree_indPolys_log_succ`).
4. **Unconditional unbounded degree separation:** for every `c : ℕ`, `IND_{2^c}` has Resolution
   width `≤ 2`, Polynomial Calculus degree `≤ 2`, and PCR degree `≤ 3` over all commutative rings,
   yet admits no Nullstellensatz refutation of degree `≤ c` over any nontrivial commutative ring
   (`Cslib.Logic.PL.exists_indPolys_pc_degree_two_and_not_ns_refutableInDegree`).

The exact `n < 2 ^ d` Nullstellensatz degree characterization is proved cleanly via Bennett's
reversible pebble game on the path graph `0 → 1 → … → n - 1` ([LiTrompVitanyi1998]):
monomial supports reachable from `∅` with `≤ d` pebbles define a linear functional annihilating
all degree-`≤ d` Nullstellensatz combinations of `indPolys n R` when `2 ^ d ≤ n`, while time
reversal on the split `[0, 2^(d-1))` vs. `[2^(d-1), n)` proves no vertex `≥ 2^d - 1` is reachable;
conversely, recursive reversible pebbling of `0 → … → n - 1` when `n < 2 ^ d` telescopes directly
into a degree-`d` Nullstellensatz refutation without even using the Boolean axioms.

Note that this is a **degree** separation (`O(1)` vs. `Θ(log n)`): `IND_n` has polynomial-size
Nullstellensatz refutations, whereas exponential Nullstellensatz size gaps are proved separately
for Tseitin formulas in characteristic `≠ 2`.

## Main definitions

* `Cslib.Logic.PL.indCNF`: the propositional induction principle `IND_n` as a `CNF (Fin n)`.
* `Cslib.Logic.PL.indPolys`: the Boolean polynomial system `(indCNF n).toBoolPolys R ++
  Algebraic.boolAxioms (Fin n) R`.

## Main results

* `Cslib.Logic.PL.not_satisfiable_indCNF`: `indCNF n` is unsatisfiable for `1 ≤ n`.
* `Cslib.Logic.PL.resolution_refutableInWidth_indCNF`,
  `Cslib.Logic.PL.resolution_refutableInSize_indCNF`: width-`2`, `(2 * n + 1)`-line resolution
  refutations of `indCNF n`.
* `Cslib.Logic.PL.pc_refutableInDegree_indPolys`, `Cslib.Logic.PL.pc_refutableInSize_indPolys`,
  `Cslib.Logic.PL.pcr_refutableInDegree_indCNF`: degree-`2`, size-`4 * n` PC refutations and
  degree-`3` PCR refutations over every commutative ring.
* `Cslib.Logic.PL.lt_two_pow_of_ns_refutableInDegree_indPolys`,
  `Cslib.Logic.PL.log_two_succ_le_of_ns_refutableInDegree_indPolys`: exact `n < 2 ^ d`
  (`Nat.log 2 n + 1 ≤ d`) Nullstellensatz degree lower bound over every nontrivial commutative
  ring.
* `Cslib.Logic.PL.ns_refutableInDegree_indPolys_of_lt_two_pow`,
  `Cslib.Logic.PL.ns_refutableInDegree_indPolys_log_succ`,
  `Cslib.Logic.PL.ns_refutableInDegree_indPolys_iff`: matching Nullstellensatz degree upper bound
  and exact `NS.RefutableInDegree (indPolys n R) d ↔ n < 2 ^ d` characterization.
* `Cslib.Logic.PL.exists_indPolys_pc_degree_two_and_not_ns_refutableInDegree`: unconditional
  unbounded degree separation of `PC`, `PCR`, and `Resolution` from `Nullstellensatz`.

## References

* [S. R. Buss, T. Pitassi, *Good Degree Bounds on Nullstellensatz Refutations of the Induction
  Principle*, JCSS 57(2), 162–171, 1998][BussPitassi1998]
* [M. Clegg, J. Edmonds, R. Impagliazzo, *Using the Groebner Basis Algorithm to Find Proofs of
  Unsatisfiability*, STOC 1996][CleggEdmondsImpagliazzo1996]
* [M. Li, J. Tromp, P. Vitányi, *Reversible Simulation of Irreversible Computation by Pebble
  Games*, Physica D 120, 168–176, 1998][LiTrompVitanyi1998]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial

universe u

/-! ### The propositional induction principle `IND_n` -/

/-- The propositional induction principle `IND_n` on `n` variables (`[]` when `n = 0`).
For `1 ≤ n`, it consists of the base unit clause `[x_0]`, the `n - 1` step clauses
`[¬x_i, x_{i + 1}]` for `i + 1 < n`, and the negated conclusion `[¬x_{n - 1}]`. -/
@[expose] def indCNF (n : ℕ) : CNF (Fin n) :=
  if hn : 1 ≤ n then
    [(⟨0, hn⟩, true)] ::
      ((List.finRange (n - 1)).map
          (fun i => [(⟨i.val, by omega⟩, false), (⟨i.val + 1, by omega⟩, true)]) ++
        [[(⟨n - 1, by omega⟩, false)]])
  else
    []

/-- The Boolean polynomial encoding of `IND_n` over a commutative ring `R`, consisting of the
clause polynomials `(indCNF n).toBoolPolys R` together with the Boolean axioms
`X v ^ 2 - X v`. -/
@[expose] noncomputable def indPolys (n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (Fin n) R) :=
  (indCNF n).toBoolPolys R ++ Algebraic.boolAxioms (Fin n) R

/-- `indCNF n` has `n + 1` clauses for every `1 ≤ n`. -/
theorem indCNF_length {n : ℕ} (hn : 1 ≤ n) : (indCNF n).length = n + 1 := by
  simp only [indCNF, dite_eq_left hn, List.length_cons, List.length_append, List.length_map,
    List.length_finRange, List.length_nil]
  omega

/-- Every clause of `indCNF n` has length at most `2`. -/
theorem length_le_two_of_mem_indCNF {n : ℕ} {c : Clause (Fin n)} (hc : c ∈ indCNF n) :
    c.length ≤ 2 := by
  by_cases hn : 1 ≤ n
  · simp only [indCNF, dite_eq_left hn, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨_, rfl⟩ | rfl <;> simp
  · simp only [indCNF, dite_eq_right hn, List.not_mem_nil] at hc

/-- Every clause of `indCNF n` has width at most `2`. -/
theorem width_le_two_of_mem_indCNF {n : ℕ} {c : Clause (Fin n)} (hc : c ∈ indCNF n) :
    c.width ≤ 2 :=
  (List.toFinset_card_le c).trans (length_le_two_of_mem_indCNF hc)

private theorem startClause_mem_indCNF {n : ℕ} (hn : 1 ≤ n) :
    [(⟨0, hn⟩, true)] ∈ indCNF n := by
  simp only [indCNF, dite_eq_left hn, List.mem_cons, true_or]

private theorem stepClause_mem_indCNF {n : ℕ} {i : ℕ} (hi : i + 1 < n) :
    [(⟨i, by omega⟩, false), (⟨i + 1, hi⟩, true)] ∈ indCNF n := by
  have hn : 1 ≤ n := by omega
  simp only [indCNF, dite_eq_left hn, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and]
  exact Or.inr (Or.inl ⟨⟨i, by omega⟩, rfl⟩)

private theorem endClause_mem_indCNF {n : ℕ} (hn : 1 ≤ n) :
    [(⟨n - 1, by omega⟩, false)] ∈ indCNF n := by
  simp only [indCNF, dite_eq_left hn, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false]
  exact Or.inr (Or.inr trivial)

/-- For every `1 ≤ n`, `indCNF n` is unsatisfiable. -/
theorem not_satisfiable_indCNF {n : ℕ} (hn : 1 ≤ n) : ¬ (indCNF n).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have htrue : ∀ i (hi : i < n), σ ⟨i, hi⟩ = true := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 := hσ _ (startClause_mem_indCNF hn)
      simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at h0
      exact h0
    | succ i ih =>
      intro hi
      have hstep := hσ _ (stepClause_mem_indCNF hi)
      simp only [Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left] at hstep
      rcases hstep with hfalse | hnext
      · have hprev := ih (by omega)
        rw [hprev] at hfalse
        exact Bool.noConfusion hfalse
      · exact hnext
  have hend := hσ _ (endClause_mem_indCNF hn)
  simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at hend
  have hlast := htrue (n - 1) (by omega)
  rw [hlast] at hend
  exact Bool.noConfusion hend

/-! ### Resolution upper bounds -/

private theorem exists_resolution_unit_indCNF {n : ℕ} (hn : 1 ≤ n) :
    ∀ k (hk : k < n), ∃ ls, (indCNF n).IsProof ls ∧ [(⟨k, hk⟩, true)] ∈ ls ∧
      ls.length ≤ 2 * k + 1 ∧ ∀ c ∈ ls, c.width ≤ 2 := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨[[(⟨0, hk⟩, true)]], CNF.IsProof.nil.mem (startClause_mem_indCNF hn),
      List.mem_cons_self, by simp, fun c hc => ?_⟩
    obtain rfl := List.mem_singleton.mp hc
    exact (List.toFinset_card_le _).trans (by simp)
  | succ k ih =>
    intro hk
    obtain ⟨ls, hls, hmem, hlen, hw⟩ := ih (by omega)
    let v : Fin n := ⟨k, by omega⟩
    let w : Fin n := ⟨k + 1, hk⟩
    let cstep : Clause (Fin n) := [(v, false), (w, true)]
    have hstep : cstep ∈ indCNF n := stepClause_mem_indCNF hk
    have hres : Clause.resolvent [(v, true)] cstep v = [(w, true)] := by
      simp [Clause.resolvent, cstep]
    have h1 : (indCNF n).IsProof (cstep :: ls) := hls.mem hstep
    have h2 : (indCNF n).IsProof ([(w, true)] :: cstep :: ls) := by
      have hr := h1.resolvent v (List.mem_cons_of_mem _ hmem) List.mem_cons_self
        List.mem_cons_self List.mem_cons_self
      rwa [hres] at hr
    refine ⟨[(w, true)] :: cstep :: ls, h2, List.mem_cons_self,
      by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact (List.toFinset_card_le _).trans (by simp)
    · rcases List.mem_cons.mp hc' with rfl | hc''
      · exact (List.toFinset_card_le _).trans (by simp [cstep])
      · exact hw c hc''

/-- `indCNF n` admits a single resolution refutation simultaneously of length at most `2 * n + 1`
and clause width at most `2`. -/
theorem exists_resolution_refutation_indCNF {n : ℕ} (hn : 1 ≤ n) :
    ∃ ls, (indCNF n).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 2 * n + 1 ∧ ∀ c ∈ ls, c.width ≤ 2 := by
  obtain ⟨ls, hls, hmem, hlen, hw⟩ := exists_resolution_unit_indCNF hn (n - 1) (by omega)
  let v : Fin n := ⟨n - 1, by omega⟩
  let cend : Clause (Fin n) := [(v, false)]
  have hend : cend ∈ indCNF n := endClause_mem_indCNF hn
  have hres : Clause.resolvent [(v, true)] cend v = [] := by
    simp [Clause.resolvent, cend]
  have h1 : (indCNF n).IsProof (cend :: ls) := hls.mem hend
  have h2 : (indCNF n).IsProof ([] :: cend :: ls) := by
    have hr := h1.resolvent v (List.mem_cons_of_mem _ hmem) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
    rwa [hres] at hr
  refine ⟨[] :: cend :: ls, h2, List.mem_cons_self, by simp only [List.length_cons]; omega,
    fun c hc => ?_⟩
  rcases List.mem_cons.mp hc with rfl | hc'
  · simp
  · rcases List.mem_cons.mp hc' with rfl | hc''
    · exact (List.toFinset_card_le _).trans (by simp [cend])
    · exact hw c hc''

/-- `indCNF n` has a width-`2` resolution refutation for every `1 ≤ n`. -/
theorem resolution_refutableInWidth_indCNF {n : ℕ} (hn : 1 ≤ n) :
    (indCNF n).RefutableInWidth 2 := by
  obtain ⟨ls, hls, hnil, -, hw⟩ := exists_resolution_refutation_indCNF hn
  exact ⟨ls, hls, hnil, hw⟩

/-- `indCNF n` has a resolution refutation with at most `2 * n + 1` lines for every `1 ≤ n`. -/
theorem resolution_refutableInSize_indCNF {n : ℕ} (hn : 1 ≤ n) :
    (indCNF n).RefutableInSize (2 * n + 1) := by
  obtain ⟨ls, hls, hnil, hlen, -⟩ := exists_resolution_refutation_indCNF hn
  exact ⟨ls, hls, hnil, hlen⟩

/-! ### Polynomial encoding identities -/

private theorem toBoolPoly_startClause (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Clause.toBoolPoly R ([(⟨0, hn⟩, true)] : Clause (Fin n)) = 1 - X ⟨0, hn⟩ := by
  simp [Clause.toBoolPoly_cons, Literal.truthPoly]

private theorem toBoolPoly_stepClause (R : Type*) [CommRing R] {n : ℕ} {i : ℕ} (hi : i + 1 < n) :
    Clause.toBoolPoly R ([(⟨i, by omega⟩, false), (⟨i + 1, hi⟩, true)] : Clause (Fin n)) =
      X ⟨i, by omega⟩ * (1 - X ⟨i + 1, hi⟩) := by
  simp [Clause.toBoolPoly_cons, Literal.truthPoly]

private theorem toBoolPoly_endClause (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Clause.toBoolPoly R ([(⟨n - 1, by omega⟩, false)] : Clause (Fin n)) =
      X ⟨n - 1, by omega⟩ := by
  simp [Clause.toBoolPoly_cons, Literal.truthPoly]

private theorem startPoly_mem_toBoolPolys (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (1 - X (⟨0, hn⟩ : Fin n) : MvPolynomial (Fin n) R) ∈ (indCNF n).toBoolPolys R := by
  rw [← toBoolPoly_startClause R hn]
  exact List.mem_map.mpr ⟨_, startClause_mem_indCNF hn, rfl⟩

private theorem stepPoly_mem_toBoolPolys (R : Type*) [CommRing R] {n : ℕ} {i : ℕ}
    (hi : i + 1 < n) :
    (X (⟨i, by omega⟩ : Fin n) * (1 - X (⟨i + 1, hi⟩ : Fin n)) : MvPolynomial (Fin n) R) ∈
      (indCNF n).toBoolPolys R := by
  rw [← toBoolPoly_stepClause R hi]
  exact List.mem_map.mpr ⟨_, stepClause_mem_indCNF hi, rfl⟩

private theorem endPoly_mem_toBoolPolys (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (X (⟨n - 1, by omega⟩ : Fin n) : MvPolynomial (Fin n) R) ∈ (indCNF n).toBoolPolys R := by
  rw [← toBoolPoly_endClause R hn]
  exact List.mem_map.mpr ⟨_, endClause_mem_indCNF hn, rfl⟩

/-! ### Polynomial Calculus and PCR upper bounds -/

private theorem neg_monomial_eq {V R : Type*} [CommRing R] (s : V →₀ ℕ) (a : R) :
    -(monomial s a : MvPolynomial V R) = monomial s (-a) :=
  (map_neg (monomial s) a).symm

private theorem totalDegree_X_le_one {V R : Type*} [CommRing R] (v : V) :
    (X v : MvPolynomial V R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

private theorem card_support_one_le {V R : Type*} [CommRing R] :
    (1 : MvPolynomial V R).support.card ≤ 1 := by
  rw [show (1 : MvPolynomial V R) = monomial 0 1 from rfl]
  exact (Finset.card_le_card support_monomial_subset).trans (by simp)

private theorem card_support_X_le {V R : Type*} [CommRing R] (v : V) :
    (X v : MvPolynomial V R).support.card ≤ 1 := by
  rw [X]
  exact (Finset.card_le_card support_monomial_subset).trans (by simp)

private theorem card_support_X_mul_X_le {V R : Type*} [CommRing R] (u v : V) :
    (X u * X v : MvPolynomial V R).support.card ≤ 1 := by
  rw [X, X, monomial_mul_monomial, mul_one]
  exact (Finset.card_le_card support_monomial_subset).trans (by simp)

private theorem card_support_one_sub_X_le {V R : Type*} [CommRing R] (v : V) :
    (1 - X v : MvPolynomial V R).support.card ≤ 2 := by
  classical
  rw [sub_eq_add_neg]
  refine (Finset.card_le_card support_add).trans ((Finset.card_union_le _ _).trans ?_)
  have hneg : (-X v : MvPolynomial V R).support.card ≤ 1 := by
    rw [X, neg_monomial_eq]
    exact (Finset.card_le_card support_monomial_subset).trans (by simp)
  have h1 := card_support_one_le (V := V) (R := R)
  omega

private theorem card_support_X_mul_one_sub_X_le {V R : Type*} [CommRing R] (u v : V) :
    (X u * (1 - X v) : MvPolynomial V R).support.card ≤ 2 := by
  classical
  rw [mul_sub, mul_one, sub_eq_add_neg]
  refine (Finset.card_le_card support_add).trans ((Finset.card_union_le _ _).trans ?_)
  have hneg : (-(X u * X v) : MvPolynomial V R).support.card ≤ 1 := by
    rw [X, X, monomial_mul_monomial, mul_one, neg_monomial_eq]
    exact (Finset.card_le_card support_monomial_subset).trans (by simp)
  have h1 := card_support_X_le (R := R) u
  omega

private theorem totalDegree_one_sub_X_le {V R : Type*} [CommRing R] (v : V) :
    (1 - X v : MvPolynomial V R).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) (totalDegree_X_le_one v))

private theorem totalDegree_X_mul_X_le {V R : Type*} [CommRing R] (u v : V) :
    (X u * X v : MvPolynomial V R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_X_le_one u) (totalDegree_X_le_one v))

private theorem totalDegree_X_mul_one_sub_X_le {V R : Type*} [CommRing R] (u v : V) :
    (X u * (1 - X v) : MvPolynomial V R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_X_le_one u) (totalDegree_one_sub_X_le v))

private theorem exists_pc_var_indPolys (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∀ k (hk : k < n),
      ∃ ls, PC.IsProof (indPolys n R) ls ∧ X ⟨n - 1 - k, by omega⟩ ∈ ls ∧
        PC.size ls ≤ 4 * k + 1 ∧ PC.degree ls ≤ 2 := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨[X ⟨n - 1, by omega⟩],
      PC.IsProof.nil.mem (List.mem_append_left _ (endPoly_mem_toBoolPolys R hn)),
      List.mem_cons_self, ?_, ?_⟩
    · simp only [PC.size_cons, PC.size_nil, add_zero]
      exact (card_support_X_le (R := R) _).trans (by omega)
    · simp only [PC.degree_cons, PC.degree_nil, max_le_iff]
      exact ⟨(totalDegree_X_le_one _).trans (by omega), Nat.zero_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨ls, hls, hmem, hsize, hdeg⟩ := ih (by omega)
    let i : Fin n := ⟨n - 1 - (k + 1), by omega⟩
    let j : Fin n := ⟨n - 1 - k, by omega⟩
    have hij : i.val + 1 = j.val := by simp only [i, j]; omega
    have hstep_mem : (X i * (1 - X j) : MvPolynomial (Fin n) R) ∈ indPolys n R := by
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij.symm
      rw [hj]
      exact List.mem_append_left _ (stepPoly_mem_toBoolPolys R (i := i.val) (by omega))
    have h1 : PC.IsProof (indPolys n R) ((X i * X j) :: ls) := hls.mulVar i hmem
    have h2 : PC.IsProof (indPolys n R) ((X i * (1 - X j)) :: (X i * X j) :: ls) :=
      h1.mem hstep_mem
    have hlin : C (1 : R) * (X i * (1 - X j)) + C (1 : R) * (X i * X j) =
        (X i : MvPolynomial (Fin n) R) := by
      rw [C_1, one_mul, one_mul]; ring
    have h3 : PC.IsProof (indPolys n R) (X i :: (X i * (1 - X j)) :: (X i * X j) :: ls) := by
      have h := h2.linear (1 : R) 1 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      rwa [hlin] at h
    refine ⟨X i :: (X i * (1 - X j)) :: (X i * X j) :: ls, h3, List.mem_cons_self, ?_, ?_⟩
    · simp only [PC.size_cons]
      have hs1 := card_support_X_le (R := R) i
      have hs2 := card_support_X_mul_one_sub_X_le (R := R) i j
      have hs3 := card_support_X_mul_X_le (R := R) i j
      omega
    · simp only [PC.degree_cons, max_le_iff]
      exact ⟨(totalDegree_X_le_one i).trans (by omega),
        totalDegree_X_mul_one_sub_X_le i j, totalDegree_X_mul_X_le i j, hdeg⟩

/-- Over every commutative ring `R`, `indPolys n R` admits a single Polynomial Calculus refutation
simultaneously of monomial size at most `4 * n` and degree at most `2` (using only the clause
polynomials, without the Boolean axioms). -/
theorem exists_pc_refutation_indPolys (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∃ ls, PC.IsProof (indPolys n R) ls ∧ 1 ∈ ls ∧ PC.size ls ≤ 4 * n ∧ PC.degree ls ≤ 2 := by
  obtain ⟨ls, hls, hmem, hsize, hdeg⟩ := exists_pc_var_indPolys R hn (n - 1) (by omega)
  have hzero : (⟨n - 1 - (n - 1), by omega⟩ : Fin n) = ⟨0, hn⟩ :=
    Fin.ext (by simp only [Nat.sub_self])
  rw [hzero] at hmem
  let p0 : MvPolynomial (Fin n) R := 1 - X (⟨0, hn⟩ : Fin n)
  have hstart : p0 ∈ indPolys n R := List.mem_append_left _ (startPoly_mem_toBoolPolys R hn)
  have h1 : PC.IsProof (indPolys n R) (p0 :: ls) := hls.mem hstart
  have hlin : C (1 : R) * p0 + C (1 : R) * X (⟨0, hn⟩ : Fin n) =
      (1 : MvPolynomial (Fin n) R) := by
    simp only [p0, C_1, one_mul]; ring
  have h2 : PC.IsProof (indPolys n R) (1 :: p0 :: ls) := by
    have h := h1.linear (1 : R) 1 List.mem_cons_self (List.mem_cons_of_mem _ hmem)
    rwa [hlin] at h
  refine ⟨1 :: p0 :: ls, h2, List.mem_cons_self, ?_, ?_⟩
  · simp only [PC.size_cons]
    have hs1 := card_support_one_le (V := Fin n) (R := R)
    have hs2 := card_support_one_sub_X_le (R := R) (⟨0, hn⟩ : Fin n)
    change (1 : MvPolynomial (Fin n) R).support.card +
        ((1 - X (⟨0, hn⟩ : Fin n) : MvPolynomial (Fin n) R).support.card + PC.size ls) ≤ 4 * n
    omega
  · simp only [PC.degree_cons, max_le_iff]
    exact ⟨by rw [totalDegree_one]; omega, (totalDegree_one_sub_X_le _).trans (by omega), hdeg⟩

/-- Over every commutative ring `R`, `indPolys n R` has a Polynomial Calculus refutation of
degree at most `2` [CleggEdmondsImpagliazzo1996]. -/
theorem pc_refutableInDegree_indPolys (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    PC.RefutableInDegree (indPolys n R) 2 := by
  obtain ⟨ls, hls, h1, -, hdeg⟩ := exists_pc_refutation_indPolys R hn
  exact ⟨ls, hls, h1, hdeg⟩

/-- Over every commutative ring `R`, `indPolys n R` has a Polynomial Calculus refutation of
monomial size at most `4 * n`. -/
theorem pc_refutableInSize_indPolys (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    PC.RefutableInSize (indPolys n R) (4 * n) := by
  obtain ⟨ls, hls, h1, hsize, -⟩ := exists_pc_refutation_indPolys R hn
  exact ⟨ls, hls, h1, hsize⟩

/-- Over every commutative ring `R`, `(indCNF n).toPCRPolys R` has a Polynomial Calculus
Resolution refutation of degree at most `3`. -/
theorem pcr_refutableInDegree_indCNF (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    PC.RefutableInDegree ((indCNF n).toPCRPolys R) 3 :=
  (resolution_refutableInWidth_indCNF hn).pcr_refutableInDegree

/-! ### Reversible pebble game on the path `0 → 1 → … → n - 1` -/

/-- One addition move of Bennett's reversible pebble game on `Fin n`: a pebble may be added at `j`
when `j = 0` or `j - 1 ∈ S`. -/
private def RevPebbleAdd {n : ℕ} (S T : Finset (Fin n)) : Prop :=
  ∃ j : Fin n, j ∉ S ∧ T = insert j S ∧
    (j.val = 0 ∨ ∃ h : 0 < j.val, (⟨j.val - 1, by omega⟩ : Fin n) ∈ S)

/-- A reversible pebble move: stay put, add one pebble, or remove one pebble under the same
predecessor condition. -/
private def RevPebbleStep {n : ℕ} (S T : Finset (Fin n)) : Prop :=
  S = T ∨ RevPebbleAdd S T ∨ RevPebbleAdd T S

private theorem RevPebbleStep.symm {n : ℕ} {S T : Finset (Fin n)} (h : RevPebbleStep S T) :
    RevPebbleStep T S := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- A `d`-pebble reversible pebbling trajectory of length `L` on `Fin n`. -/
private def RevPebblePath (d n L : ℕ) (p : Fin (L + 1) → Finset (Fin n)) : Prop :=
  (∀ t, (p t).card ≤ d) ∧ ∀ t : Fin L, RevPebbleStep (p t.castSucc) (p t.succ)

/-- A pebble configuration `S` is `d`-reachable on `Fin n` if it can be reached from `∅` by a
`d`-pebble reversible trajectory. -/
private def RevPebbleReach (d n : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ L p, RevPebblePath d n L p ∧ p 0 = ∅ ∧ p (Fin.last L) = S

private theorem revPebbleReach_empty (d n : ℕ) : RevPebbleReach d n ∅ :=
  ⟨0, fun _ => ∅, ⟨fun _ => by simp, fun t => Fin.elim0 t⟩, rfl, rfl⟩

private theorem RevPebblePath.mono_pebbles {d d' n L : ℕ} {p : Fin (L + 1) → Finset (Fin n)}
    (hp : RevPebblePath d n L p) (hd : d ≤ d') : RevPebblePath d' n L p :=
  ⟨fun t => (hp.1 t).trans hd, hp.2⟩

private theorem RevPebblePath.reverse {d n L : ℕ} {p : Fin (L + 1) → Finset (Fin n)}
    (hp : RevPebblePath d n L p) : RevPebblePath d n L (fun t => p t.rev) := by
  refine ⟨fun t => hp.1 t.rev, fun t => ?_⟩
  dsimp only
  have h1 : t.castSucc.rev = t.rev.succ := by
    apply Fin.ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
  have h2 : t.succ.rev = t.rev.castSucc := by
    apply Fin.ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
  rw [h1, h2]
  exact (hp.2 t.rev).symm

private theorem RevPebblePath.slice {d n L : ℕ} {p : Fin (L + 1) → Finset (Fin n)}
    (hp : RevPebblePath d n L p) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) :
    RevPebblePath d n (b - a) (fun u => p ⟨a + u.val, by omega⟩) := by
  refine ⟨fun u => hp.1 ⟨a + u.val, by omega⟩, fun u => ?_⟩
  have hstep := hp.2 ⟨a + u.val, by omega⟩
  convert hstep using 2
  · apply Fin.ext; simp only [Fin.val_castSucc]
  · apply Fin.ext; simp only [Fin.val_succ]; omega

private theorem RevPebblePath.trans {d n L₁ L₂ : ℕ}
    {p₁ : Fin (L₁ + 1) → Finset (Fin n)} {p₂ : Fin (L₂ + 1) → Finset (Fin n)}
    (h₁ : RevPebblePath d n L₁ p₁) (h₂ : RevPebblePath d n L₂ p₂)
    (hjoin : p₁ (Fin.last L₁) = p₂ 0) :
    ∃ p : Fin (L₁ + L₂ + 1) → Finset (Fin n),
      RevPebblePath d n (L₁ + L₂) p ∧ p 0 = p₁ 0 ∧ p (Fin.last (L₁ + L₂)) = p₂ (Fin.last L₂) := by
  let p : Fin (L₁ + L₂ + 1) → Finset (Fin n) := fun t =>
    if h : t.val ≤ L₁ then p₁ ⟨t.val, by omega⟩ else p₂ ⟨t.val - L₁, by omega⟩
  refine ⟨p, ⟨fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
  · dsimp only [p]
    split_ifs with h
    · exact h₁.1 _
    · exact h₂.1 _
  · by_cases hlt : t.val < L₁
    · have ht1 : t.castSucc.val ≤ L₁ := by simp only [Fin.val_castSucc]; omega
      have ht2 : t.succ.val ≤ L₁ := by simp only [Fin.val_succ]; omega
      simp only [p, dite_eq_left ht1, dite_eq_left ht2]
      exact h₁.2 ⟨t.val, hlt⟩
    · by_cases heq : t.val = L₁
      · have ht1 : t.castSucc.val ≤ L₁ := by simp only [Fin.val_castSucc]; omega
        have ht2 : ¬ t.succ.val ≤ L₁ := by simp only [Fin.val_succ]; omega
        simp only [p, dite_eq_left ht1, dite_eq_right ht2]
        have hleft : (⟨t.castSucc.val, by omega⟩ : Fin (L₁ + 1)) = Fin.last L₁ :=
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
        rw [hleft, hjoin]
        have hright : (⟨t.succ.val - L₁, by omega⟩ : Fin (L₂ + 1)) =
            (⟨0, by omega⟩ : Fin L₂).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hright]
        exact h₂.2 ⟨0, by omega⟩
      · have ht1 : ¬ t.castSucc.val ≤ L₁ := by simp only [Fin.val_castSucc]; omega
        have ht2 : ¬ t.succ.val ≤ L₁ := by simp only [Fin.val_succ]; omega
        simp only [p, dite_eq_right ht1, dite_eq_right ht2]
        have hs := h₂.2 ⟨t.val - L₁, by omega⟩
        have hleft : (⟨t.castSucc.val - L₁, by omega⟩ : Fin (L₂ + 1)) =
            (⟨t.val - L₁, by omega⟩ : Fin L₂).castSucc :=
          Fin.ext (by simp only [Fin.val_castSucc])
        have hright : (⟨t.succ.val - L₁, by omega⟩ : Fin (L₂ + 1)) =
            (⟨t.val - L₁, by omega⟩ : Fin L₂).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hleft, hright]
        exact hs
  · simp only [p, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    rfl
  · by_cases hL₂ : L₂ = 0
    · subst hL₂
      simp only [p, Fin.val_last, Nat.add_zero, le_refl, ↓reduceDIte]
      exact hjoin
    · have hgt : ¬ (Fin.last (L₁ + L₂)).val ≤ L₁ := by simp only [Fin.val_last]; omega
      simp only [p, dite_eq_right hgt]
      congr 1
      apply Fin.ext
      simp only [Fin.val_last]
      omega

private theorem RevPebbleReach.step {d n : ℕ} {S T : Finset (Fin n)}
    (hS : RevPebbleReach d n S) (hstep : RevPebbleStep S T) (hT : T.card ≤ d) :
    RevPebbleReach d n T := by
  obtain ⟨L, p, hp, hp0, hpL⟩ := hS
  have h1 : RevPebblePath d n 1 (fun t => if t.val = 0 then S else T) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · fin_cases t
      · simp only [↓reduceIte]; exact hpL ▸ hp.1 (Fin.last L)
      · simp only [Nat.one_ne_zero, ↓reduceIte]; exact hT
    · fin_cases t
      simpa using hstep
  obtain ⟨q, hq, hq0, hqL⟩ := hp.trans h1 (by simpa using hpL)
  exact ⟨L + 1, q, hq, hq0.trans hp0, by simpa using hqL⟩

/-! ### Left and right projections for the exact `2 ^ d` pebbling lower bound -/

private def projLeft {n : ℕ} (M : ℕ) (hM : M ≤ n) (S : Finset (Fin n)) : Finset (Fin M) :=
  Finset.univ.filter fun x => (⟨x.val, by omega⟩ : Fin n) ∈ S

private def projRight {n : ℕ} (M : ℕ) (hM : M ≤ n) (S : Finset (Fin n)) : Finset (Fin (n - M)) :=
  Finset.univ.filter fun x => (⟨M + x.val, by omega⟩ : Fin n) ∈ S

private theorem mem_projLeft {n M : ℕ} (hM : M ≤ n) {S : Finset (Fin n)} {x : Fin M} :
    x ∈ projLeft M hM S ↔ (⟨x.val, by omega⟩ : Fin n) ∈ S := by
  simp [projLeft]

private theorem mem_projRight {n M : ℕ} (hM : M ≤ n) {S : Finset (Fin n)} {x : Fin (n - M)} :
    x ∈ projRight M hM S ↔ (⟨M + x.val, by omega⟩ : Fin n) ∈ S := by
  simp [projRight]

private theorem card_projLeft_add_card_projRight {n M : ℕ} (hM : M ≤ n) (S : Finset (Fin n)) :
    (projLeft M hM S).card + (projRight M hM S).card = S.card := by
  have hL : (projLeft M hM S).card = (S.filter fun y : Fin n => y.val < M).card := by
    refine Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨(mem_projLeft hM).mp hx, x.isLt⟩
    · intro x₁ _ x₂ _ heq
      exact Fin.ext (congrArg (Fin.val (n := n)) heq)
    · intro y hy
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      exact ⟨⟨y.val, hyM⟩, (mem_projLeft hM).mpr hyS, Fin.ext rfl⟩
  have hR : (projRight M hM S).card = (S.filter fun y : Fin n => ¬ y.val < M).card := by
    refine Finset.card_bij (fun x _ => (⟨M + x.val, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨(mem_projRight hM).mp hx, ?_⟩
      simp only [Nat.not_lt, Nat.le_add_right]
    · intro x₁ _ x₂ _ heq
      have hv : M + x₁.val = M + x₂.val := congrArg (Fin.val (n := n)) heq
      exact Fin.ext (by omega)
    · intro y hy
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      have hsub : M + (y.val - M) = y.val := by omega
      exact ⟨⟨y.val - M, by omega⟩, (mem_projRight hM).mpr (by
        convert hyS using 1; exact Fin.ext hsub), Fin.ext hsub⟩
  rw [hL, hR]
  exact Finset.card_filter_add_card_filter_not _

private theorem revPebbleAdd_projLeft {n M : ℕ} (hM : M ≤ n) {S T : Finset (Fin n)}
    (h : RevPebbleAdd S T) :
    projLeft M hM S = projLeft M hM T ∨ RevPebbleAdd (projLeft M hM S) (projLeft M hM T) := by
  obtain ⟨j, hjS, rfl, hpred⟩ := h
  by_cases hj : j.val < M
  · right
    refine ⟨⟨j.val, hj⟩, fun hmem => hjS ((mem_projLeft hM).mp hmem), ?_, ?_⟩
    · ext x
      simp only [mem_projLeft, Finset.mem_insert, Fin.ext_iff]
    · rcases hpred with h0 | ⟨hpos, hp⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hpos, (mem_projLeft hM).mpr hp⟩
  · left
    ext x
    simp only [mem_projLeft, Finset.mem_insert]
    constructor
    · exact Or.inr
    · rintro (heq | hx)
      · have : x.val = j.val := congrArg (Fin.val (n := n)) heq
        omega
      · exact hx

private theorem revPebbleStep_projLeft {n M : ℕ} (hM : M ≤ n) {S T : Finset (Fin n)}
    (h : RevPebbleStep S T) : RevPebbleStep (projLeft M hM S) (projLeft M hM T) := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · rcases revPebbleAdd_projLeft hM h with heq | hadd
    · exact Or.inl heq
    · exact Or.inr (Or.inl hadd)
  · rcases revPebbleAdd_projLeft hM h with heq | hadd
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr hadd)

private theorem revPebbleAdd_projRight {n M : ℕ} (hM : M ≤ n) {S T : Finset (Fin n)}
    (h : RevPebbleAdd S T) :
    projRight M hM S = projRight M hM T ∨ RevPebbleAdd (projRight M hM S) (projRight M hM T) := by
  obtain ⟨j, hjS, rfl, hpred⟩ := h
  by_cases hj : M ≤ j.val
  · right
    let j' : Fin (n - M) := ⟨j.val - M, by omega⟩
    have hj'_eq : (⟨M + j'.val, by omega⟩ : Fin n) = j := Fin.ext (by simp only [j']; omega)
    refine ⟨j', fun hmem => hjS (hj'_eq ▸ (mem_projRight hM).mp hmem), ?_, ?_⟩
    · ext x
      simp only [mem_projRight, Finset.mem_insert, Fin.ext_iff]
      have h2 : j'.val = j.val - M := rfl
      rw [h2]
      exact or_congr_left ⟨fun h => by omega, fun h => by omega⟩
    · by_cases heq : j.val = M
      · exact Or.inl (by simp only [j']; omega)
      · rcases hpred with h0 | ⟨hpos, hp⟩
        · omega
        · refine Or.inr ⟨by simp only [j']; omega, (mem_projRight hM).mpr ?_⟩
          convert hp using 1
          apply Fin.ext
          simp only [j']
          omega
  · left
    ext x
    simp only [mem_projRight, Finset.mem_insert]
    constructor
    · exact Or.inr
    · rintro (heq | hx)
      · have : M + x.val = j.val := congrArg (Fin.val (n := n)) heq
        omega
      · exact hx

private theorem revPebbleStep_projRight {n M : ℕ} (hM : M ≤ n) {S T : Finset (Fin n)}
    (h : RevPebbleStep S T) : RevPebbleStep (projRight M hM S) (projRight M hM T) := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · rcases revPebbleAdd_projRight hM h with heq | hadd
    · exact Or.inl heq
    · exact Or.inr (Or.inl hadd)
  · rcases revPebbleAdd_projRight hM h with heq | hadd
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr hadd)

/-- Exact reversible-pebbling reachability bound on the path `0 → 1 → … → n - 1`:
a `d`-pebble reversible trajectory starting from `∅` can never place a pebble on any vertex
`j ≥ 2 ^ d - 1` (i.e., `j.val + 1 < 2 ^ d` for every `j ∈ S`). -/
private theorem val_add_one_lt_two_pow_of_revPebbleReach :
    ∀ d n (S : Finset (Fin n)), RevPebbleReach d n S → ∀ j ∈ S, j.val + 1 < 2 ^ d := by
  intro d
  induction d with
  | zero =>
    intro n S ⟨L, p, hp, _, hpL⟩ j hj
    have h0 : S.card = 0 := Nat.eq_zero_of_le_zero (hpL ▸ hp.1 (Fin.last L))
    rw [Finset.card_eq_zero.mp h0] at hj
    exact absurd hj (Finset.notMem_empty j)
  | succ d ih =>
    intro n S ⟨L, p, hp, hp0, hpL⟩ j hj
    by_contra hge
    push Not at hge
    let M : ℕ := 2 ^ d
    have hMpos : 0 < M := Nat.pos_of_ne_zero (by positivity)
    have hMn : M ≤ n := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    let emptyTimes : Finset (Fin (L + 1)) :=
      Finset.univ.filter fun t => projRight M hMn (p t) = ∅
    have h0_mem : (0 : Fin (L + 1)) ∈ emptyTimes := by
      simp only [emptyTimes, Finset.mem_filter, Finset.mem_univ, true_and, hp0]
      ext x
      simp [mem_projRight]
    let t₁ : Fin (L + 1) := emptyTimes.max' ⟨0, h0_mem⟩
    have ht₁_empty : projRight M hMn (p t₁) = ∅ :=
      (Finset.mem_filter.mp (Finset.max'_mem emptyTimes ⟨0, h0_mem⟩)).2
    have hlast_nonempty : (projRight M hMn (p (Fin.last L))).Nonempty := by
      refine ⟨⟨j.val - M, by omega⟩, (mem_projRight hMn).mpr ?_⟩
      rw [hpL]
      convert hj using 1
      apply Fin.ext
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      change M + (j.val - M) = j.val
      omega
    have ht₁_lt : t₁.val < L := by
      by_contra hnot
      have heq : t₁ = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [heq] at ht₁_empty
      exact hlast_nonempty.ne_empty ht₁_empty
    have hR_pos : ∀ t : Fin (L + 1), t₁.val < t.val → (projRight M hMn (p t)).Nonempty := by
      intro t ht
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have htmem : t ∈ emptyTimes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hle : t ≤ t₁ := Finset.le_max' emptyTimes t htmem
      exact absurd hle (not_le_of_gt (show t₁ < t from ht))
    let t₁_next : Fin (L + 1) := ⟨t₁.val + 1, by omega⟩
    have hM_pred_mem : (⟨M - 1, by omega⟩ : Fin M) ∈ projLeft M hMn (p t₁_next) := by
      have hstep : RevPebbleStep (p t₁) (p t₁_next) := by
        simpa only [Fin.castSucc_mk, Fin.succ_mk, t₁_next] using hp.2 ⟨t₁.val, ht₁_lt⟩
      have hne_next : (projRight M hMn (p t₁_next)).Nonempty :=
        hR_pos t₁_next (by simp only [t₁_next]; omega)
      rcases hstep with heq | ⟨u, huS, huT, hpred⟩ | ⟨u, huS, huT, -⟩
      · rw [← heq, ht₁_empty] at hne_next
        exact absurd rfl hne_next.ne_empty
      · obtain ⟨x, hx⟩ := hne_next
        have hx' : (⟨M + x.val, by omega⟩ : Fin n) ∈ p t₁_next := (mem_projRight hMn).mp hx
        rw [huT] at hx'
        rcases Finset.mem_insert.mp hx' with hxu | hxS
        · have hu_ge : M ≤ u.val := by
            have hv := congrArg (Fin.val (n := n)) hxu
            change M + x.val = u.val at hv
            omega
          rcases hpred with hu0 | ⟨hupos, hupred⟩
          · omega
          · have hu_eq : u.val = M := by
              by_contra hne
              have hpredR : (⟨u.val - 1 - M, by omega⟩ : Fin (n - M)) ∈
                  projRight M hMn (p t₁) := by
                rw [mem_projRight]
                convert hupred using 1
                apply Fin.ext
                change M + (u.val - 1 - M) = u.val - 1
                omega
              rw [ht₁_empty] at hpredR
              exact Finset.notMem_empty _ hpredR
            rw [mem_projLeft, huT]
            refine Finset.mem_insert_of_mem ?_
            convert hupred using 1
            apply Fin.ext
            change M - 1 = u.val - 1
            omega
        · have hxR : x ∈ projRight M hMn (p t₁) := (mem_projRight hMn).mpr hxS
          rw [ht₁_empty] at hxR
          exact absurd hxR (Finset.notMem_empty x)
      · obtain ⟨x, hx⟩ := hne_next
        have hx' : (⟨M + x.val, by omega⟩ : Fin n) ∈ p t₁_next := (mem_projRight hMn).mp hx
        have hxS : (⟨M + x.val, by omega⟩ : Fin n) ∈ p t₁ := by
          rw [huT]; exact Finset.mem_insert_of_mem hx'
        have hxR : x ∈ projRight M hMn (p t₁) := (mem_projRight hMn).mpr hxS
        rw [ht₁_empty] at hxR
        exact absurd hxR (Finset.notMem_empty x)
    have hL_nonempty : ∀ t : Fin (L + 1), t₁.val < t.val → (projLeft M hMn (p t)).Nonempty := by
      intro t₀ ht₀
      by_contra hLempty
      rw [Finset.not_nonempty_iff_eq_empty] at hLempty
      have hslice := hp.slice (a := t₁.val + 1) (b := t₀.val) (by omega) (by omega)
      have hrev := hslice.reverse
      let q : Fin (t₀.val - (t₁.val + 1) + 1) → Finset (Fin M) :=
        fun u => projLeft M hMn (p ⟨t₁.val + 1 + u.rev.val, by omega⟩)
      have hq : RevPebblePath d M (t₀.val - (t₁.val + 1)) q := by
        refine ⟨fun u => ?_, fun u => revPebbleStep_projLeft hMn (hrev.2 u)⟩
        let tcur : Fin (L + 1) := ⟨t₁.val + 1 + u.rev.val, by omega⟩
        have hsum := card_projLeft_add_card_projRight hMn (p tcur)
        have hRcard : 1 ≤ (projRight M hMn (p tcur)).card :=
          Finset.one_le_card.mpr (hR_pos tcur (by simp only [tcur]; omega))
        have htot := hp.1 tcur
        change (projLeft M hMn (p tcur)).card ≤ d
        omega
      have hq0 : q 0 = ∅ := by
        have hidx : (⟨t₁.val + 1 + (0 : Fin (t₀.val - (t₁.val + 1) + 1)).rev.val, by omega⟩ :
            Fin (L + 1)) = t₀ := by
          apply Fin.ext; simp only [Fin.val_rev, Fin.val_zero]; omega
        simpa only [q, hidx] using hLempty
      have hqL : q (Fin.last (t₀.val - (t₁.val + 1))) = projLeft M hMn (p t₁_next) := by
        have hidx : (⟨t₁.val + 1 + (Fin.last (t₀.val - (t₁.val + 1))).rev.val, by omega⟩ :
            Fin (L + 1)) = t₁_next := by
          apply Fin.ext; simp only [Fin.val_rev, Fin.val_last, t₁_next]; omega
        simp only [q, hidx]
      have hreachL : RevPebbleReach d M (projLeft M hMn (p t₁_next)) :=
        ⟨t₀.val - (t₁.val + 1), q, hq, hq0, hqL⟩
      have hlt := ih M (projLeft M hMn (p t₁_next)) hreachL ⟨M - 1, by omega⟩ hM_pred_mem
      have hval : (⟨M - 1, by omega⟩ : Fin M).val = M - 1 := rfl
      rw [hval] at hlt
      have : M = 2 ^ d := rfl
      omega
    have hsliceR := hp.slice (a := t₁.val) (b := L) (by omega) le_rfl
    let r : Fin (L - t₁.val + 1) → Finset (Fin (n - M)) :=
      fun u => projRight M hMn (p ⟨t₁.val + u.val, by omega⟩)
    have hr : RevPebblePath d (n - M) (L - t₁.val) r := by
      refine ⟨fun u => ?_, fun u => revPebbleStep_projRight hMn (hsliceR.2 u)⟩
      by_cases hu0 : u.val = 0
      · have hidx : (⟨t₁.val + u.val, by omega⟩ : Fin (L + 1)) = t₁ :=
          Fin.ext (by simp only [hu0, Nat.add_zero])
        simp only [r, hidx, ht₁_empty, Finset.card_empty, Nat.zero_le]
      · let tcur : Fin (L + 1) := ⟨t₁.val + u.val, by omega⟩
        have hsum := card_projLeft_add_card_projRight hMn (p tcur)
        have hLcard : 1 ≤ (projLeft M hMn (p tcur)).card :=
          Finset.one_le_card.mpr (hL_nonempty tcur (by simp only [tcur]; omega))
        have htot := hp.1 tcur
        change (projRight M hMn (p tcur)).card ≤ d
        omega
    have hr0 : r 0 = ∅ := by
      have hidx : (⟨t₁.val + (0 : Fin (L - t₁.val + 1)).val, by omega⟩ : Fin (L + 1)) = t₁ :=
        Fin.ext (by simp)
      simp only [r, hidx, ht₁_empty]
    have hrL : r (Fin.last (L - t₁.val)) = projRight M hMn (p (Fin.last L)) := by
      have hidx : (⟨t₁.val + (Fin.last (L - t₁.val)).val, by omega⟩ : Fin (L + 1)) =
          Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
      simp only [r, hidx]
    have hreachR : RevPebbleReach d (n - M) (projRight M hMn (p (Fin.last L))) :=
      ⟨L - t₁.val, r, hr, hr0, hrL⟩
    have hjR : (⟨j.val - M, by omega⟩ : Fin (n - M)) ∈ projRight M hMn (p (Fin.last L)) := by
      rw [mem_projRight, hpL]
      convert hj using 1
      apply Fin.ext
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      change M + (j.val - M) = j.val
      omega
    have hlt := ih (n - M) (projRight M hMn (p (Fin.last L))) hreachR ⟨j.val - M, by omega⟩ hjR
    have hval : (⟨j.val - M, by omega⟩ : Fin (n - M)).val = j.val - M := rfl
    rw [hval] at hlt
    have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    omega

/-! ### Exact Nullstellensatz degree lower bound via the pebbling dual -/

private theorem card_support_le_degree {V : Type*} (m : V →₀ ℕ) :
    m.support.card ≤ m.degree := by
  change m.support.card ≤ ∑ v ∈ m.support, m v
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)

private theorem support_add_single {V : Type*} [DecidableEq V] (m : V →₀ ℕ) (v : V)
    {k : ℕ} (hk : k ≠ 0) : (m + Finsupp.single v k).support = insert v m.support := by
  ext w
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases hw : v = w
  · subst hw; simp [hk]
  · simp [hw, Ne.symm hw]

private theorem one_le_totalDegree_one_sub_X {V R : Type*} [CommRing R] [Nontrivial R] (v : V) :
    1 ≤ (1 - X v : MvPolynomial V R).totalDegree := by
  classical
  have hne : (0 : V →₀ ℕ) ≠ Finsupp.single v (1 : ℕ) :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hmem : Finsupp.single v (1 : ℕ) ∈ (1 - X v : MvPolynomial V R).support := by
    rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_one, coeff_X]
    simp only [ite_eq_right hne, zero_sub]
    exact neg_ne_zero.mpr (one_ne_zero (α := R))
  have hdeg : (Finsupp.single v (1 : ℕ)).sum (fun _ k => k) = 1 := by simp
  exact hdeg ▸ le_totalDegree hmem

private theorem two_le_totalDegree_X_mul_one_sub_X {V R : Type*} [CommRing R] [Nontrivial R]
    {u v : V} (huv : u ≠ v) :
    2 ≤ (X u * (1 - X v) : MvPolynomial V R).totalDegree := by
  classical
  let e : V →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
  have hne : Finsupp.single u (1 : ℕ) ≠ e := by
    intro heq
    have hv := congrArg (fun f : V →₀ ℕ => f v) heq
    simp only [e, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right huv, ↓reduceIte,
      zero_add] at hv
    exact Nat.zero_ne_one hv
  have hmem : e ∈ (X u * (1 - X v) : MvPolynomial V R).support := by
    rw [mem_support_iff, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub_apply, coeff_X, X, X,
        monomial_mul_monomial,
      mul_one, coeff_monomial]
    simp only [ite_eq_right hne, e, ↓reduceIte, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have hdeg : e.sum (fun _ k => k) = 2 := by
    change e.degree = 2
    simp only [e, map_add, Finsupp.degree_single]
  exact hdeg ▸ le_totalDegree hmem

open Classical in
private noncomputable def reachCoeff {R : Type*} [CommRing R] (d n : ℕ)
    (S : Finset (Fin n)) (c : R) : R :=
  if RevPebbleReach d n S then c else 0

private theorem reachCoeff_zero {R : Type*} [CommRing R] (d n : ℕ) (S : Finset (Fin n)) :
    reachCoeff d n S (0 : R) = 0 := by
  classical
  simp [reachCoeff]

private theorem reachCoeff_add {R : Type*} [CommRing R] (d n : ℕ) (S : Finset (Fin n))
    (a b : R) :
    reachCoeff d n S (a + b) = reachCoeff d n S a + reachCoeff d n S b := by
  classical
  unfold reachCoeff
  split_ifs <;> simp

private theorem reachCoeff_of_pos {R : Type*} [CommRing R] {d n : ℕ} {S : Finset (Fin n)}
    (h : RevPebbleReach d n S) (c : R) : reachCoeff d n S c = c := by
  classical
  simp [reachCoeff, h]

private theorem reachCoeff_of_neg {R : Type*} [CommRing R] {d n : ℕ} {S : Finset (Fin n)}
    (h : ¬ RevPebbleReach d n S) (c : R) : reachCoeff d n S c = 0 := by
  classical
  simp [reachCoeff, h]

private theorem reachCoeff_add_neg_of_iff {R : Type*} [CommRing R] {d n : ℕ}
    {S T : Finset (Fin n)} (h : RevPebbleReach d n S ↔ RevPebbleReach d n T) (c : R) :
    reachCoeff d n S c + reachCoeff d n T (-c) = 0 := by
  classical
  by_cases hS : RevPebbleReach d n S
  · rw [reachCoeff_of_pos hS, reachCoeff_of_pos (h.mp hS), add_neg_cancel]
  · rw [reachCoeff_of_neg hS, reachCoeff_of_neg (fun hT => hS (h.mpr hT)), add_zero]

/-- The `R`-linear pebbling dual functional `Φ_d`: sums coefficients of monomials whose support is
`d`-pebble-reachable from `∅`. -/
private noncomputable def evalReach {R : Type*} [CommRing R] (d n : ℕ)
    (p : MvPolynomial (Fin n) R) : R :=
  ∑ m ∈ p.support, reachCoeff d n m.support (p.coeff m)

private theorem evalReach_eq_sum_of_subset {R : Type*} [CommRing R] (d n : ℕ)
    {p : MvPolynomial (Fin n) R} {s : Finset (Fin n →₀ ℕ)} (hs : p.support ⊆ s) :
    evalReach d n p = ∑ m ∈ s, reachCoeff d n m.support (p.coeff m) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, reachCoeff_zero]

private theorem evalReach_zero {R : Type*} [CommRing R] (d n : ℕ) :
    evalReach (R := R) d n 0 = 0 := by
  simp [evalReach]

private theorem evalReach_add {R : Type*} [CommRing R] (d n : ℕ)
    (p q : MvPolynomial (Fin n) R) :
    evalReach d n (p + q) = evalReach d n p + evalReach d n q := by
  classical
  let s : Finset (Fin n →₀ ℕ) := p.support ∪ q.support
  rw [evalReach_eq_sum_of_subset d n (s := s) support_add,
    evalReach_eq_sum_of_subset d n (s := s) Finset.subset_union_left,
    evalReach_eq_sum_of_subset d n (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, reachCoeff_add]

private theorem evalReach_sum {ι R : Type*} [CommRing R] (d n : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) R) :
    evalReach d n (∑ i ∈ s, f i) = ∑ i ∈ s, evalReach d n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalReach_zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, evalReach_add, ih]

private theorem evalReach_monomial {R : Type*} [CommRing R] (d n : ℕ)
    (m : Fin n →₀ ℕ) (c : R) :
    evalReach d n (monomial m c) = reachCoeff d n m.support c := by
  classical
  rw [evalReach_eq_sum_of_subset d n (s := {m}) support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, ite_eq_left rfl]

private theorem evalReach_one {R : Type*} [CommRing R] (d n : ℕ) :
    evalReach (R := R) d n 1 = 1 := by
  rw [show (1 : MvPolynomial (Fin n) R) = monomial 0 1 from rfl, evalReach_monomial]
  have h0 : (0 : Fin n →₀ ℕ).support = ∅ := Finsupp.support_zero
  rw [h0, reachCoeff_of_pos (revPebbleReach_empty d n)]

private theorem evalReach_start_mul_monomial {R : Type*} [CommRing R] {d n : ℕ} (hn : 1 ≤ n)
    {m : Fin n →₀ ℕ} (hm : m.support.card + 1 ≤ d) (c : R) :
    evalReach d n ((1 - X ⟨0, hn⟩) * monomial m c) = 0 := by
  have heq : (1 - X ⟨0, hn⟩ : MvPolynomial (Fin n) R) * monomial m c =
      monomial m c + monomial (Finsupp.single ⟨0, hn⟩ 1 + m) (-c) := by
    rw [sub_mul, one_mul, X, monomial_mul_monomial, one_mul, sub_eq_add_neg, neg_monomial_eq]
  rw [heq, evalReach_add, evalReach_monomial, evalReach_monomial, add_comm (Finsupp.single _ 1),
    support_add_single m ⟨0, hn⟩ one_ne_zero]
  refine reachCoeff_add_neg_of_iff ?_ c
  by_cases h0 : ⟨0, hn⟩ ∈ m.support
  · rw [Finset.insert_eq_of_mem h0]
  · have hstep : RevPebbleStep m.support (insert ⟨0, hn⟩ m.support) :=
      Or.inr (Or.inl ⟨⟨0, hn⟩, h0, rfl, Or.inl rfl⟩)
    exact ⟨fun h => h.step hstep (by rw [Finset.card_insert_of_notMem h0]; exact hm),
      fun h => h.step hstep.symm (by omega)⟩

private theorem evalReach_step_mul_monomial {R : Type*} [CommRing R] {d n i : ℕ}
    (hi : i + 1 < n) {m : Fin n →₀ ℕ} (hm : m.support.card + 2 ≤ d) (c : R) :
    evalReach d n ((X ⟨i, by omega⟩ * (1 - X ⟨i + 1, hi⟩)) * monomial m c) = 0 := by
  let u : Fin n := ⟨i, by omega⟩
  let v : Fin n := ⟨i + 1, hi⟩
  have heq : (X u * (1 - X v) : MvPolynomial (Fin n) R) * monomial m c =
      monomial (m + Finsupp.single u 1) c +
        monomial ((m + Finsupp.single u 1) + Finsupp.single v 1) (-c) := by
    rw [mul_sub, mul_one, sub_mul, X, X, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, one_mul, one_mul, one_mul, sub_eq_add_neg, neg_monomial_eq]
    ac_rfl
  rw [heq, evalReach_add, evalReach_monomial, evalReach_monomial,
    support_add_single (m + Finsupp.single u 1) v one_ne_zero,
    support_add_single m u one_ne_zero]
  let T : Finset (Fin n) := insert u m.support
  have hTcard : T.card ≤ m.support.card + 1 := Finset.card_insert_le u m.support
  refine reachCoeff_add_neg_of_iff ?_ c
  change RevPebbleReach d n T ↔ RevPebbleReach d n (insert v T)
  by_cases hv : v ∈ T
  · rw [Finset.insert_eq_of_mem hv]
  · have hstep : RevPebbleStep T (insert v T) := by
      refine Or.inr (Or.inl ⟨v, hv, rfl, Or.inr ⟨by simp only [v]; omega, ?_⟩⟩)
      have hu : (⟨v.val - 1, by omega⟩ : Fin n) = u := Fin.ext (by simp only [u, v]; omega)
      rw [hu]
      exact Finset.mem_insert_self u m.support
    exact ⟨fun h => h.step hstep (by rw [Finset.card_insert_of_notMem hv]; omega),
      fun h => h.step hstep.symm (by omega)⟩

private theorem evalReach_end_mul_monomial {R : Type*} [CommRing R] {d n : ℕ} (hn : 1 ≤ n)
    (hnd : 2 ^ d ≤ n) (m : Fin n →₀ ℕ) (c : R) :
    evalReach d n (X ⟨n - 1, by omega⟩ * monomial m c) = 0 := by
  let v : Fin n := ⟨n - 1, by omega⟩
  have heq : (X v : MvPolynomial (Fin n) R) * monomial m c =
      monomial (m + Finsupp.single v 1) c := by
    rw [X, monomial_mul_monomial, one_mul, add_comm]
  rw [heq, evalReach_monomial, support_add_single m v one_ne_zero]
  refine reachCoeff_of_neg ?_ c
  intro hreach
  have hlt := val_add_one_lt_two_pow_of_revPebbleReach d n _ hreach v
    (Finset.mem_insert_self v m.support)
  simp only [v] at hlt
  omega

private theorem evalReach_boolAxiom_mul_monomial {R : Type*} [CommRing R] {d n : ℕ}
    (v : Fin n) (m : Fin n →₀ ℕ) (c : R) :
    evalReach d n (Algebraic.boolAxiom v * monomial m c) = 0 := by
  have heq : (Algebraic.boolAxiom v : MvPolynomial (Fin n) R) * monomial m c =
      monomial (m + Finsupp.single v 2) c + monomial (m + Finsupp.single v 1) (-c) := by
    rw [Algebraic.boolAxiom, sub_mul, X_pow_eq_monomial, X, monomial_mul_monomial,
      monomial_mul_monomial, one_mul, sub_eq_add_neg, neg_monomial_eq,
      add_comm (Finsupp.single v 2), add_comm (Finsupp.single v 1)]
  rw [heq, evalReach_add, evalReach_monomial, evalReach_monomial,
    support_add_single m v (by decide : (2 : ℕ) ≠ 0),
    support_add_single m v one_ne_zero]
  exact reachCoeff_add_neg_of_iff Iff.rfl c

/-- **Exact Nullstellensatz degree lower bound on `IND_n`** [BussPitassi1998]:
over every nontrivial commutative ring `R`, any Nullstellensatz refutation of `indPolys n R`
of degree at most `d` requires `n < 2 ^ d`. -/
theorem lt_two_pow_of_ns_refutableInDegree_indPolys (R : Type*) [CommRing R] [Nontrivial R]
    {n d : ℕ} (hn : 1 ≤ n) (hd : NS.RefutableInDegree (indPolys n R) d) : n < 2 ^ d := by
  by_contra hge
  push Not at hge
  obtain ⟨P, hP, hdeg⟩ := hd
  rw [NS.degree_le_iff] at hdeg
  have hterm : ∀ idx : Fin (indPolys n R).length,
      evalReach d n ((indPolys n R).get idx * P idx) = 0 := by
    intro idx
    by_cases hPi : P idx = 0
    · rw [hPi, mul_zero, evalReach_zero]
    · have hsum_deg := hdeg idx hPi
      have hmem := List.get_mem (indPolys n R) idx
      rw [P idx |>.as_sum, Finset.mul_sum, evalReach_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_card : m.support.card ≤ (P idx).totalDegree :=
        (card_support_le_degree m).trans (le_totalDegree hm)
      rcases List.mem_append.mp hmem with hclause | hbool
      · obtain ⟨c, hc, hce⟩ := List.mem_map.mp hclause
        simp only [indCNF, dite_eq_left hn, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_finRange, true_and, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | ⟨i, rfl⟩ | rfl
        · rw [toBoolPoly_startClause R hn] at hce
          rw [← hce] at hsum_deg ⊢
          have h1 := one_le_totalDegree_one_sub_X (R := R) (⟨0, hn⟩ : Fin n)
          exact evalReach_start_mul_monomial hn (by omega) _
        · rw [toBoolPoly_stepClause R (i := i.val) (by omega)] at hce
          rw [← hce] at hsum_deg ⊢
          have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
            intro heq
            have hv := congrArg (Fin.val (n := n)) heq
            change i.val = i.val + 1 at hv
            omega
          have h2 := two_le_totalDegree_X_mul_one_sub_X (R := R) hne
          exact evalReach_step_mul_monomial (by omega) (by omega) _
        · rw [toBoolPoly_endClause R hn] at hce
          rw [← hce]
          exact evalReach_end_mul_monomial hn hge m _
      · obtain ⟨v, hv⟩ := Algebraic.mem_boolAxioms.mp hbool
        rw [← hv]
        exact evalReach_boolAxiom_mul_monomial v m _
  have h1 : (1 : R) = 0 := by
    calc
      (1 : R) = evalReach d n (1 : MvPolynomial (Fin n) R) := (evalReach_one d n).symm
      _ = evalReach d n (∑ idx, (indPolys n R).get idx * P idx) := by rw [hP]
      _ = ∑ idx, evalReach d n ((indPolys n R).get idx * P idx) := evalReach_sum d n _ _
      _ = 0 := Finset.sum_eq_zero fun idx _ => hterm idx
  exact one_ne_zero h1

/-- Over every nontrivial commutative ring `R`, every Nullstellensatz refutation of `indPolys n R`
has degree at least `Nat.log 2 n + 1` [BussPitassi1998]. -/
theorem log_two_succ_le_of_ns_refutableInDegree_indPolys (R : Type*) [CommRing R] [Nontrivial R]
    {n d : ℕ} (hn : 1 ≤ n) (hd : NS.RefutableInDegree (indPolys n R) d) :
    Nat.log 2 n + 1 ≤ d := by
  have hlt := lt_two_pow_of_ns_refutableInDegree_indPolys R hn hd
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow : 2 ^ Nat.log 2 n < 2 ^ d := lt_of_le_of_lt hle hlt
  have hlog : Nat.log 2 n < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-! ### Exact matching Nullstellensatz degree upper bound via reversible pebbling -/

private def embedPrefixEmb {n M : ℕ} (hM : M ≤ n) : Fin M ↪ Fin n :=
  ⟨fun x => ⟨x.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h)⟩

private theorem embedPrefixEmb_val {n M : ℕ} (hM : M ≤ n) (x : Fin M) :
    (embedPrefixEmb hM x).val = x.val := rfl

private def embedPrefix {n M : ℕ} (hM : M ≤ n) (S : Finset (Fin M)) : Finset (Fin n) :=
  S.map (embedPrefixEmb hM)

private def shiftEmb {n M : ℕ} (hM : M ≤ n) : Fin (n - M) ↪ Fin n :=
  ⟨fun x => ⟨M + x.val, by omega⟩, fun x₁ x₂ h => by
    have hv : M + x₁.val = M + x₂.val := congrArg (Fin.val (n := n)) h
    exact Fin.ext (by omega)⟩

private theorem shiftEmb_val {n M : ℕ} (hM : M ≤ n) (x : Fin (n - M)) :
    (shiftEmb hM x).val = M + x.val := rfl

private theorem revPebbleStep_embedPrefix {n M : ℕ} (hM : M ≤ n) {S T : Finset (Fin M)}
    (h : RevPebbleStep S T) : RevPebbleStep (embedPrefix hM S) (embedPrefix hM T) := by
  have hadd : ∀ {A B : Finset (Fin M)}, RevPebbleAdd A B →
      RevPebbleAdd (embedPrefix hM A) (embedPrefix hM B) := by
    rintro A B ⟨j, hjA, rfl, hpred⟩
    refine ⟨embedPrefixEmb hM j, ?_, ?_, ?_⟩
    · intro hmem
      obtain ⟨x, hxA, hxj⟩ := Finset.mem_map.mp hmem
      exact hjA (((embedPrefixEmb hM).injective hxj) ▸ hxA)
    · ext y
      simp only [embedPrefix, Finset.mem_map, Finset.mem_insert]
      constructor
      · rintro ⟨x, rfl | hx, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨j, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr hx, rfl⟩
    · rcases hpred with h0 | ⟨hpos, hp⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hpos, Finset.mem_map.mpr ⟨⟨j.val - 1, by omega⟩, hp, rfl⟩⟩
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (hadd h))
  · exact Or.inr (Or.inr (hadd h))

private def liftWithAnchor {n M : ℕ} (hM0 : 0 < M) (hM : M ≤ n) (S : Finset (Fin (n - M))) :
    Finset (Fin n) :=
  insert ⟨M - 1, by omega⟩ (S.map (shiftEmb hM))

private theorem card_liftWithAnchor {n M : ℕ} (hM0 : 0 < M) (hM : M ≤ n)
    (S : Finset (Fin (n - M))) : (liftWithAnchor hM0 hM S).card = S.card + 1 := by
  have hnot : (⟨M - 1, by omega⟩ : Fin n) ∉ S.map (shiftEmb hM) := by
    intro hm
    obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hm
    have hv : M + x.val = M - 1 := by
      have := congrArg (Fin.val (n := n)) hx
      rwa [shiftEmb_val] at this
    omega
  rw [liftWithAnchor, Finset.card_insert_of_notMem hnot, Finset.card_map]

private theorem revPebbleStep_liftWithAnchor {n M : ℕ} (hM0 : 0 < M) (hM : M ≤ n)
    {S T : Finset (Fin (n - M))} (h : RevPebbleStep S T) :
    RevPebbleStep (liftWithAnchor hM0 hM S) (liftWithAnchor hM0 hM T) := by
  have hadd : ∀ {A B : Finset (Fin (n - M))}, RevPebbleAdd A B →
      RevPebbleAdd (liftWithAnchor hM0 hM A) (liftWithAnchor hM0 hM B) := by
    rintro A B ⟨j, hjA, rfl, hpred⟩
    refine ⟨shiftEmb hM j, ?_, ?_, ?_⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmap
      · have hv : M + j.val = M - 1 := by
          have := congrArg (Fin.val (n := n)) heq
          rwa [shiftEmb_val] at this
        omega
      · obtain ⟨x, hxA, hxj⟩ := Finset.mem_map.mp hmap
        exact hjA (((shiftEmb hM).injective hxj) ▸ hxA)
    · ext y
      simp only [liftWithAnchor, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro (rfl | ⟨x, rfl | hxA, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨x, hxA, rfl⟩)
      · rintro (rfl | rfl | ⟨x, hxA, rfl⟩)
        · exact Or.inr ⟨j, Or.inl rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, Or.inr hxA, rfl⟩
    · have hpos_j : 0 < (shiftEmb hM j).val := by rw [shiftEmb_val]; omega
      refine Or.inr ⟨hpos_j, ?_⟩
      rcases hpred with h0 | ⟨hpos, hp⟩
      · have heq : (⟨(shiftEmb hM j).val - 1, by omega⟩ : Fin n) = ⟨M - 1, by omega⟩ := by
          apply Fin.ext; change (shiftEmb hM j).val - 1 = M - 1; rw [shiftEmb_val]; omega
        rw [heq]
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨j.val - 1, by omega⟩, hp, ?_⟩)
        apply Fin.ext
        rw [shiftEmb_val]
        change M + (j.val - 1) = (shiftEmb hM j).val - 1
        rw [shiftEmb_val]
        omega
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (hadd h))
  · exact Or.inr (Or.inr (hadd h))

private def liftWithTop {n M : ℕ} (hM : M ≤ n) (m : Fin n) (S : Finset (Fin M)) :
    Finset (Fin n) :=
  insert m (embedPrefix hM S)

private theorem card_liftWithTop {n M : ℕ} (hM : M ≤ n) {m : Fin n} (hm : M ≤ m.val)
    (S : Finset (Fin M)) : (liftWithTop hM m S).card = S.card + 1 := by
  have hnot : m ∉ embedPrefix hM S := by
    intro hmem
    unfold embedPrefix at hmem
    obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hmem
    have hv : x.val = m.val := by
      have := congrArg (Fin.val (n := n)) hx
      rwa [embedPrefixEmb_val] at this
    omega
  rw [liftWithTop, Finset.card_insert_of_notMem hnot, embedPrefix, Finset.card_map]

private theorem revPebbleStep_liftWithTop {n M : ℕ} (hM : M ≤ n) {m : Fin n} (hm : M ≤ m.val)
    {S T : Finset (Fin M)} (h : RevPebbleStep S T) :
    RevPebbleStep (liftWithTop hM m S) (liftWithTop hM m T) := by
  have hadd : ∀ {A B : Finset (Fin M)}, RevPebbleAdd A B →
      RevPebbleAdd (liftWithTop hM m A) (liftWithTop hM m B) := by
    rintro A B ⟨j, hjA, rfl, hpred⟩
    refine ⟨embedPrefixEmb hM j, ?_, ?_, ?_⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmap
      · have hv : j.val = m.val := by
          have := congrArg (Fin.val (n := n)) heq
          rwa [embedPrefixEmb_val] at this
        omega
      · unfold embedPrefix at hmap
        obtain ⟨x, hxA, hxj⟩ := Finset.mem_map.mp hmap
        exact hjA (((embedPrefixEmb hM).injective hxj) ▸ hxA)
    · ext y
      simp only [liftWithTop, embedPrefix, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro (rfl | ⟨x, rfl | hxA, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨x, hxA, rfl⟩)
      · rintro (rfl | rfl | ⟨x, hxA, rfl⟩)
        · exact Or.inr ⟨j, Or.inl rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, Or.inr hxA, rfl⟩
    · rcases hpred with h0 | ⟨hpos, hp⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hpos, Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨⟨j.val - 1, by omega⟩, hp, rfl⟩)⟩
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (hadd h))
  · exact Or.inr (Or.inr (hadd h))

/-- Recursive Bennett pebbling: for `d ≥ 1` and `m < 2 ^ (d - 1)`, the singleton `{m}` is
`d`-pebble-reachable from `∅`. -/
private theorem revPebbleReach_singleton :
    ∀ d n (m : Fin n), m.val < 2 ^ d → RevPebbleReach (d + 1) n {m} := by
  intro d
  induction d with
  | zero =>
    intro n m hm
    have hm0 : m.val = 0 := by omega
    have hstep : RevPebbleStep (∅ : Finset (Fin n)) {m} :=
      Or.inr (Or.inl ⟨m, Finset.notMem_empty m, by simp, Or.inl hm0⟩)
    exact (revPebbleReach_empty 1 n).step hstep (by simp)
  | succ d ih =>
    intro n m hm
    let M : ℕ := 2 ^ d
    by_cases hlt : m.val < M
    · obtain ⟨L, p, hp, hp0, hpL⟩ := ih n m hlt
      exact ⟨L, p, hp.mono_pebbles (by omega), hp0, hpL⟩
    · have hMpos : 0 < M := Nat.pos_of_ne_zero (by positivity)
      have hMn : M ≤ n := by omega
      obtain ⟨L₁, p₁, hp₁, hp₁0, hp₁L⟩ := ih M ⟨M - 1, by omega⟩ (by simp only [M]; omega)
      have hp₁_n : RevPebblePath (d + 2) n L₁ (fun t => embedPrefix hMn (p₁ t)) :=
        ⟨fun t => by
            dsimp only; rw [embedPrefix, Finset.card_map]; exact (hp₁.1 t).trans (by omega),
          fun t => revPebbleStep_embedPrefix hMn (hp₁.2 t)⟩
      have hsub : m.val - M < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      obtain ⟨L₂, p₂, hp₂, hp₂0, hp₂L⟩ := ih (n - M) ⟨m.val - M, by omega⟩ hsub
      have hp₂_n : RevPebblePath (d + 2) n L₂ (fun t => liftWithAnchor hMpos hMn (p₂ t)) :=
        ⟨fun t => by rw [card_liftWithAnchor]; exact Nat.add_le_add_right (hp₂.1 t) 1,
          fun t => revPebbleStep_liftWithAnchor hMpos hMn (hp₂.2 t)⟩
      have hjoin₁₂ : embedPrefix hMn (p₁ (Fin.last L₁)) = liftWithAnchor hMpos hMn (p₂ 0) := by
        rw [hp₁L, hp₂0]
        ext y
        simp only [embedPrefix, liftWithAnchor, Finset.mem_map, Finset.mem_singleton,
          Finset.mem_insert, Finset.notMem_empty, false_and, exists_false, or_false, exists_eq_left]
        have h1 : embedPrefixEmb hMn ⟨M - 1, by omega⟩ = ⟨M - 1, by omega⟩ :=
          Fin.ext (embedPrefixEmb_val hMn _)
        rw [h1, eq_comm]
      obtain ⟨q₁₂, hq₁₂, hq₁₂0, hq₁₂L⟩ := hp₁_n.trans hp₂_n hjoin₁₂
      have hp₃_n : RevPebblePath (d + 2) n L₁ (fun t => liftWithTop hMn m (p₁ t.rev)) :=
        ⟨fun t => by rw [card_liftWithTop hMn (by omega)]; exact Nat.add_le_add_right (hp₁.1 _) 1,
          fun t => revPebbleStep_liftWithTop hMn (by omega) (hp₁.reverse.2 t)⟩
      have hjoin₂₃ : liftWithAnchor hMpos hMn (p₂ (Fin.last L₂)) =
          liftWithTop hMn m (p₁ (0 : Fin (L₁ + 1)).rev) := by
        have hrev0 : (0 : Fin (L₁ + 1)).rev = Fin.last L₁ := by
          apply Fin.ext; simp
        rw [hp₂L, hrev0, hp₁L]
        ext y
        simp only [liftWithAnchor, liftWithTop, embedPrefix, Finset.mem_insert, Finset.mem_map,
          Finset.mem_singleton, exists_eq_left]
        have hm_eq : shiftEmb hMn ⟨m.val - M, by omega⟩ = m := by
          apply Fin.ext; rw [shiftEmb_val]; change M + (m.val - M) = m.val; omega
        have ha_eq : embedPrefixEmb hMn ⟨M - 1, by omega⟩ = ⟨M - 1, by omega⟩ :=
          Fin.ext (embedPrefixEmb_val hMn _)
        rw [hm_eq, ha_eq, eq_comm (a := m), eq_comm (a := (⟨M - 1, by omega⟩ : Fin n))]
        exact or_comm
      obtain ⟨q, hq, hq0, hqL⟩ := hq₁₂.trans hp₃_n (hq₁₂L.trans hjoin₂₃)
      refine ⟨_, q, hq, ?_, ?_⟩
      · rw [hq0, hq₁₂0, hp₁0]
        simp [embedPrefix]
      · have hrevL : (Fin.last L₁).rev = 0 := by apply Fin.ext; simp
        rw [hqL, hrevL, hp₁0]
        ext y
        simp [liftWithTop, embedPrefix]

/-- For every `d` and every vertex `j < 2 ^ d - 1` (`j.val + 1 < 2 ^ d`), some configuration
containing `j` is `d`-pebble-reachable from `∅`. -/
private theorem exists_revPebbleReach_mem :
    ∀ d n (j : Fin n), j.val + 1 < 2 ^ d → ∃ S : Finset (Fin n), j ∈ S ∧ RevPebbleReach d n S := by
  intro d
  induction d with
  | zero =>
    intro n j hj
    omega
  | succ d ih =>
    intro n j hj
    by_cases hlt : j.val < 2 ^ d
    · exact ⟨{j}, Finset.mem_singleton_self j, revPebbleReach_singleton d n j hlt⟩
    · let M : ℕ := 2 ^ d
      have hMpos : 0 < M := Nat.pos_of_ne_zero (by positivity)
      have hMn : M ≤ n := by omega
      obtain ⟨L₁, p₁, hp₁, hp₁0, hp₁L⟩ :=
        revPebbleReach_singleton d n ⟨M - 1, by omega⟩ (by simp only [M]; omega)
      have hsub : (j.val - M) + 1 < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      obtain ⟨S₂, hjS₂, L₂, p₂, hp₂, hp₂0, hp₂L⟩ := ih (n - M) ⟨j.val - M, by omega⟩ hsub
      have hp₂_n : RevPebblePath (d + 1) n L₂ (fun t => liftWithAnchor hMpos hMn (p₂ t)) :=
        ⟨fun t => by rw [card_liftWithAnchor]; exact Nat.add_le_add_right (hp₂.1 t) 1,
          fun t => revPebbleStep_liftWithAnchor hMpos hMn (hp₂.2 t)⟩
      have hjoin : p₁ (Fin.last L₁) = liftWithAnchor hMpos hMn (p₂ 0) := by
        rw [hp₁L, hp₂0]
        ext y
        simp [liftWithAnchor]
      obtain ⟨q, hq, hq0, hqL⟩ := hp₁.trans hp₂_n hjoin
      refine ⟨liftWithAnchor hMpos hMn S₂, ?_, L₁ + L₂, q, hq, hq0.trans hp₁0, hp₂L ▸ hqL⟩
      refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨j.val - M, by omega⟩, hjS₂, ?_⟩)
      apply Fin.ext
      rw [shiftEmb_val]
      change M + (j.val - M) = j.val
      omega

/-- The squarefree monomial `∏ v ∈ S, X v`. -/
private noncomputable def setMono {V R : Type*} [CommRing R] (S : Finset V) :
    MvPolynomial V R :=
  ∏ v ∈ S, X v

private theorem totalDegree_setMono_le {V R : Type*} [CommRing R] (S : Finset V) :
    (setMono (R := R) S).totalDegree ≤ S.card := by
  calc
    (setMono (R := R) S).totalDegree ≤ ∑ v ∈ S, (X v : MvPolynomial V R).totalDegree :=
      totalDegree_finsetProd S _
    _ ≤ ∑ _ ∈ S, 1 := Finset.sum_le_sum fun v _ => totalDegree_X_le_one v
    _ = S.card := by simp

private theorem sum_fin_sub_telescope {M : Type*} [AddCommGroup M] :
    ∀ {L : ℕ} (a : Fin (L + 1) → M),
      (∑ t : Fin L, (a t.castSucc - a t.succ)) = a 0 - a (Fin.last L) := by
  intro L
  induction L with
  | zero => intro a; simp
  | succ L ih =>
    intro a
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin L, (a i.castSucc.castSucc - a i.castSucc.succ) =
        ∑ i : Fin L, (a i.castSucc.castSucc - a i.succ.castSucc) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.castSucc_succ]
    rw [hcast, ih (fun t => a t.castSucc)]
    have h0 : (0 : Fin (L + 1)).castSucc = (0 : Fin (L + 2)) := rfl
    have hsuc : (Fin.last L).succ = Fin.last (L + 1) := by apply Fin.ext; simp
    rw [h0, hsuc]
    abel

private theorem exists_ns_step_of_revPebbleAdd {R : Type*} [CommRing R] {n d : ℕ} (hn : 1 ≤ n)
    {S T : Finset (Fin n)} (h : RevPebbleAdd S T) (hT : T.card ≤ d) :
    ∃ f g : MvPolynomial (Fin n) R,
      f ∈ (indCNF n).toBoolPolys R ∧
      f * g = setMono S - setMono T ∧
      f.totalDegree + g.totalDegree ≤ d := by
  obtain ⟨j, hjS, rfl, hpred⟩ := h
  have hTcard : S.card + 1 ≤ d := by rwa [Finset.card_insert_of_notMem hjS] at hT
  rcases hpred with h0 | ⟨hpos, hp⟩
  · have hj0 : j = ⟨0, hn⟩ := Fin.ext h0
    let p0 : MvPolynomial (Fin n) R := 1 - X (⟨0, hn⟩ : Fin n)
    have hp0 : p0 ∈ (indCNF n).toBoolPolys R := startPoly_mem_toBoolPolys R hn
    refine ⟨p0, setMono S, hp0, ?_, ?_⟩
    · rw [hj0] at hjS
      simp only [p0, setMono, hj0, Finset.prod_insert hjS]
      ring
    · have h1 := totalDegree_one_sub_X_le (R := R) (⟨0, hn⟩ : Fin n)
      have h2 := totalDegree_setMono_le (R := R) S
      change (1 - X (⟨0, hn⟩ : Fin n) : MvPolynomial (Fin n) R).totalDegree +
          (setMono (R := R) S).totalDegree ≤ d
      omega
  · let k : Fin n := ⟨j.val - 1, by omega⟩
    let S' : Finset (Fin n) := S.erase k
    have hS_eq : setMono (R := R) S = X k * setMono S' := by
      rw [setMono, setMono, Finset.mul_prod_erase S _ hp]
    have hT_eq : setMono (R := R) (insert j S) = X j * (X k * setMono S') := by
      rw [setMono, Finset.prod_insert hjS, ← setMono, hS_eq]
    have hkval : k.val = j.val - 1 := rfl
    have hkj : (⟨k.val + 1, by omega⟩ : Fin n) = j :=
      Fin.ext (by change k.val + 1 = j.val; omega)
    refine ⟨X k * (1 - X j), setMono S', ?_, ?_, ?_⟩
    · rw [← hkj]
      exact stepPoly_mem_toBoolPolys R (i := k.val) (by omega)
    · rw [hS_eq, hT_eq]
      ring
    · have h1 := totalDegree_X_mul_one_sub_X_le (R := R) k j
      have h2 := totalDegree_setMono_le (R := R) S'
      have hSc : S'.card + 1 = S.card := Finset.card_erase_add_one hp
      omega

private theorem exists_ns_step_of_revPebbleStep {R : Type*} [CommRing R] {n d : ℕ} (hn : 1 ≤ n)
    {S T : Finset (Fin n)} (h : RevPebbleStep S T) (hS : S.card ≤ d) (hT : T.card ≤ d) :
    ∃ f g : MvPolynomial (Fin n) R,
      f ∈ (indCNF n).toBoolPolys R ∧
      f * g = setMono S - setMono T ∧
      (g ≠ 0 → f.totalDegree + g.totalDegree ≤ d) := by
  rcases h with rfl | h | h
  · let p0 : MvPolynomial (Fin n) R := 1 - X (⟨0, hn⟩ : Fin n)
    exact ⟨p0, 0, startPoly_mem_toBoolPolys R hn, by simp, fun h0 => absurd rfl h0⟩
  · obtain ⟨f, g, hf, heq, hdeg⟩ := exists_ns_step_of_revPebbleAdd (R := R) hn h hT
    exact ⟨f, g, hf, heq, fun _ => hdeg⟩
  · obtain ⟨f, g, hf, heq, hdeg⟩ := exists_ns_step_of_revPebbleAdd (R := R) hn h hS
    refine ⟨f, -g, hf, ?_, fun _ => ?_⟩
    · rw [mul_neg, heq]; ring
    · rw [totalDegree_neg]; exact hdeg

/-- Matching Nullstellensatz degree upper bound without Boolean axioms: over every commutative
ring `R`, whenever `1 ≤ n < 2 ^ d`, `(indCNF n).toBoolPolys R` has a Nullstellensatz refutation
of degree at most `d`. -/
theorem ns_refutableInDegree_toBoolPolys_indCNF_of_lt_two_pow (R : Type*) [CommRing R]
    {n d : ℕ} (hn : 1 ≤ n) (hnd : n < 2 ^ d) :
    NS.RefutableInDegree ((indCNF n).toBoolPolys R) d := by
  classical
  let vEnd : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨S, hvEnd, L, p, hp, hp0, hpL⟩ :=
    exists_revPebbleReach_mem d n vEnd (by simp only [vEnd]; omega)
  choose fStep gStep hfStep heqStep hdegStep using fun t : Fin L =>
    exists_ns_step_of_revPebbleStep (R := R) hn (hp.2 t) (hp.1 t.castSucc) (hp.1 t.succ)
  let f : Option (Fin L) → MvPolynomial (Fin n) R := fun
    | some t => fStep t
    | none => X vEnd
  let g : Option (Fin L) → MvPolynomial (Fin n) R := fun
    | some t => gStep t
    | none => setMono (S.erase vEnd)
  have hf : ∀ x ∈ (Finset.univ : Finset (Option (Fin L))), f x ∈ (indCNF n).toBoolPolys R := by
    rintro (none | t) _
    · exact endPoly_mem_toBoolPolys R hn
    · exact hfStep t
  have hd : ∀ x ∈ (Finset.univ : Finset (Option (Fin L))), g x ≠ 0 →
      (f x).totalDegree + (g x).totalDegree ≤ d := by
    rintro (none | t) _ hne
    · have h1 := totalDegree_X_le_one (R := R) vEnd
      have h2 := totalDegree_setMono_le (R := R) (S.erase vEnd)
      have hSc : (S.erase vEnd).card + 1 = S.card := Finset.card_erase_add_one hvEnd
      have hSd : S.card ≤ d := hpL ▸ hp.1 (Fin.last L)
      change (X vEnd : MvPolynomial (Fin n) R).totalDegree +
          (setMono (R := R) (S.erase vEnd)).totalDegree ≤ d
      omega
    · exact hdegStep t hne
  obtain ⟨P, hP, hPd⟩ := NS.exists_isProof_of_sum Finset.univ f g hf hd
  refine ⟨P, hP.trans ?_, hPd⟩
  rw [Fintype.sum_option]
  have hsum_step : ∑ t : Fin L, f (some t) * g (some t) =
      setMono (R := R) (p 0) - setMono (R := R) (p (Fin.last L)) := by
    calc
      ∑ t : Fin L, f (some t) * g (some t) =
          ∑ t : Fin L, (setMono (R := R) (p t.castSucc) - setMono (R := R) (p t.succ)) :=
        Finset.sum_congr rfl fun t _ => heqStep t
      _ = setMono (R := R) (p 0) - setMono (R := R) (p (Fin.last L)) :=
        sum_fin_sub_telescope fun t => setMono (R := R) (p t)
  have hnone : f none * g none = setMono (R := R) S := by
    simp only [f, g, setMono]
    exact Finset.mul_prod_erase S (fun v => (X v : MvPolynomial (Fin n) R)) hvEnd
  have hempty : setMono (R := R) (∅ : Finset (Fin n)) = 1 := by
    simp [setMono]
  rw [hnone, hsum_step, hp0, hpL, hempty]
  ring

/-- Over every commutative ring `R`, whenever `1 ≤ n < 2 ^ d`, `indPolys n R` has a
Nullstellensatz refutation of degree at most `d` [BussPitassi1998]. -/
theorem ns_refutableInDegree_indPolys_of_lt_two_pow (R : Type*) [CommRing R]
    {n d : ℕ} (hn : 1 ≤ n) (hnd : n < 2 ^ d) :
    NS.RefutableInDegree (indPolys n R) d :=
  (ns_refutableInDegree_toBoolPolys_indCNF_of_lt_two_pow R hn hnd).mono
    (List.subset_append_left _ _) le_rfl

/-- Matching Nullstellensatz degree upper bound: for every `1 ≤ n` and every commutative ring `R`,
`indPolys n R` has a Nullstellensatz refutation of degree `Nat.log 2 n + 1` [BussPitassi1998]. -/
theorem ns_refutableInDegree_indPolys_log_succ (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    NS.RefutableInDegree (indPolys n R) (Nat.log 2 n + 1) :=
  ns_refutableInDegree_indPolys_of_lt_two_pow R hn
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)

/-- **Exact Nullstellensatz degree characterization of `IND_n`** [BussPitassi1998]:
over every nontrivial commutative ring `R`, `indPolys n R` has a Nullstellensatz refutation of
degree at most `d` if and only if `n < 2 ^ d`. -/
theorem ns_refutableInDegree_indPolys_iff (R : Type*) [CommRing R] [Nontrivial R]
    {n d : ℕ} (hn : 1 ≤ n) :
    NS.RefutableInDegree (indPolys n R) d ↔ n < 2 ^ d :=
  ⟨lt_two_pow_of_ns_refutableInDegree_indPolys R hn,
    ns_refutableInDegree_indPolys_of_lt_two_pow R hn⟩

/-! ### Unconditional unbounded degree separation -/

/-- **Unconditional unbounded degree separation of `PC`, `PCR`, and `Resolution` from
`Nullstellensatz`** ([CleggEdmondsImpagliazzo1996], [BussPitassi1998]): for every degree bound
`c : ℕ`, there exists `n ≥ 1` such that `IND_n` has a width-`2` resolution refutation, a
degree-`2` Polynomial Calculus refutation and a degree-`3` PCR refutation over every commutative
ring, yet admits no Nullstellensatz refutation of degree at most `c` over any nontrivial
commutative ring. -/
theorem exists_indPolys_pc_degree_two_and_not_ns_refutableInDegree (c : ℕ) :
    ∃ n ≥ 1,
      (indCNF n).RefutableInWidth 2 ∧
      (∀ (R : Type u) [CommRing R], PC.RefutableInDegree (indPolys n R) 2) ∧
      (∀ (R : Type u) [CommRing R], PC.RefutableInDegree ((indCNF n).toPCRPolys R) 3) ∧
      (∀ (R : Type u) [CommRing R] [Nontrivial R], ¬ NS.RefutableInDegree (indPolys n R) c) := by
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  refine ⟨2 ^ c, h1, resolution_refutableInWidth_indCNF h1,
    fun R _ => pc_refutableInDegree_indPolys R h1,
    fun R _ => pcr_refutableInDegree_indCNF R h1,
    fun R _ _ hns => lt_irrefl (2 ^ c) (lt_two_pow_of_ns_refutableInDegree_indPolys R h1 hns)⟩

end Cslib.Logic.PL
