/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Computability.PCP.ReedSolomonRowDomains
public import Mathlib.Algebra.Polynomial.Bivariate
import CslibFrontier.Foundations.RingTheory.Polynomial.BivariateDegreeSplitting
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Lagrange

/-!
# Reed–Solomon rows and columns extending a word

A polynomial of degree below `q.natDegree * k` admits a bivariate evaluation table
that agrees with its evaluations on the graph of `q`. Its rows have degree below
`q.natDegree` and its columns have degree below `k`. The rows and columns can be
restricted to different evaluation sets. For the basis split in the additive
recursion, the table gives codewords at the cutoffs derived from the domain sizes.

This is the construction of the honest evaluation table in the proof of
[BenSassonSudan2008], Proposition 6.10, using the degree bounds in (6.7).
When every row and column on a product domain is a codeword, interpolation recovers
a single polynomial with both degree bounds.
-/

public section

namespace Cslib.PCP

open Polynomial Code
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F]

private theorem degree_eval_C_lt_of_coeff_degree_lt (Q : F[X][Y]) (y : F) {d : ℕ}
    (hcoeff : ∀ i, (Q.coeff i).degree < d) : (Q.eval (C y)).degree < d := by
  rw [eval_eq_sum, Polynomial.sum]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 ?_)
  intro i _
  rw [← map_pow]
  exact ((degree_mul_le _ _).trans (add_le_of_nonpos_right degree_C_le)).trans_lt (hcoeff i)

private theorem evalEval_on_graph (Q : F[X][Y]) (q : F[X]) (z : F) :
    Q.evalEval z (q.eval z) = (Q.eval q).eval z := by
  rw [← eval₂_evalRingHom]
  change Q.eval₂ (evalRingHom z) (q.eval z) =
    evalRingHom z (Q.eval₂ (RingHom.id _) q)
  rw [hom_eval₂, RingHom.comp_id]
  rfl

/-- A polynomial of degree below `q.natDegree * k` extends along the graph of a positive-degree
`q` to a table with Reed–Solomon rows of degree cutoff `q.natDegree` and columns of degree
cutoff `k`. The same table works on every choice of row and column evaluation sets. -/
theorem exists_reedSolomon_rows_columns (p q : F[X]) (hq : 0 < q.natDegree) {k : ℕ}
    (hp : p.natDegree < q.natDegree * k) :
    ∃ table : F → F → F,
      (∀ z, table z (q.eval z) = p.eval z) ∧
      (∀ y (S : Set F), (fun x : S => table x y) ∈ reedSolomon Subtype.val q.natDegree) ∧
      (∀ x (S : Set F), (fun y : S => table x y) ∈ reedSolomon Subtype.val k) := by
  obtain ⟨Q, ⟨heval, _, hcoeff⟩, _⟩ := existsUnique_eval_eq_of_natDegree_pos hq p
  have hqne : q ≠ 0 := ne_zero_of_degree_gt (natDegree_pos_iff_degree_pos.mp hq)
  have hrow (i : ℕ) : (Q.coeff i).degree < q.natDegree := by
    rw [← degree_eq_natDegree hqne]
    exact hcoeff i
  have hcolumn : Q.degree < ↑k := (degree_eval_lt_mul_iff hq Q hcoeff k).1 <|
    heval ▸ degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  refine ⟨fun x y => Q.evalEval x y, ?_, ?_, ?_⟩
  · exact fun z => (evalEval_on_graph Q q z).trans (congrArg (eval z) heval)
  · intro y S
    exact eval_mem_reedSolomon Subtype.val (degree_eval_C_lt_of_coeff_degree_lt Q y hrow)
  · intro x S
    refine mem_reedSolomon.2 ⟨Q.map (evalRingHom x), ?_, ?_⟩
    · exact degree_map_le.trans_lt hcolumn
    · funext y
      exact map_evalRingHom_eval x y Q

private theorem two_pow_div_eight_eq {k : ℕ} (hk : 5 ≤ k) :
    2 ^ k / 8 = 2 ^ (k / 2) * (2 ^ (k - k / 2) / 8) := by
  have hsplit : k / 2 + (k - k / 2) = k := by omega
  have hdvd : 8 ∣ 2 ^ (k - k / 2) := Nat.pow_dvd_pow 2 (by omega : 3 ≤ k - k / 2)
  rw [← Nat.mul_div_assoc _ hdvd, ← pow_add, hsplit]

/-- The honest table for the additive Reed–Solomon recursion. On the original graph
it agrees with the input polynomial, and each recursive row or column is a codeword
at the cutoff given by one eighth of the corresponding domain size. This is the
table construction in the proof of [BenSassonSudan2008], Proposition 6.10. -/
theorem exists_additive_reedSolomon_recursive_table [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k)
    (p : F[X]) (hp : p.natDegree < 2 ^ k / 8) :
    let split := reedSolomonSplitOfBasis v hk
    let q := split.vertical
    let rows := split.rowSpace
    let columns := split.columnSpace
    ∃ table : F → F → F,
      (∀ z ∈ Submodule.span (ZMod 2) (Set.range v), table z (q.eval z) = p.eval z) ∧
      (∀ label ∈ split.rowLabels, (fun x : rows label => table x (q.eval label)) ∈
        reedSolomon Subtype.val (Nat.card (rows label) / 8)) ∧
      (∀ x ∈ split.columnLabels, (fun y : columns => table x y) ∈
        reedSolomon Subtype.val (Nat.card columns / 8)) := by
  intro split q rows columns
  let b : Fin (k / 2) → F := fun j => v (Fin.castLE (by omega) j)
  obtain ⟨_, _, _, _, hrows, hcolumns⟩ := reedSolomon_row_column_domains_of_basis v hv hk
  have hq : q.natDegree = 2 ^ (k / 2) := natDegree_subspacePoly b
  have hdiv : 2 ^ k / 8 = q.natDegree * (2 ^ (k - k / 2) / 8) :=
    hq.symm ▸ two_pow_div_eight_eq hk
  have hpos : 0 < q.natDegree := hq ▸ Nat.two_pow_pos _
  obtain ⟨table, hagree, hrow, hcol⟩ :=
    exists_reedSolomon_rows_columns p q hpos (hdiv ▸ hp)
  refine ⟨table, fun z _ => hagree z, ?_, ?_⟩
  · intro label _
    have hcutoff : Nat.card (rows label) / 8 = q.natDegree := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hrows label, Nat.card_zmod,
        pow_add, show (2 : ℕ) ^ 3 = 8 by decide,
        Nat.mul_div_cancel _ (by decide : 0 < 8), hq]
    rw [hcutoff]
    exact hrow (q.eval label) (rows label)
  · intro x _
    have hcutoff : Nat.card columns = 2 ^ (k - k / 2) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hcolumns, Nat.card_zmod]
    rw [hcutoff]
    exact hcol x columns

/-- Restrict a low-bidegree polynomial to the additive split's input graph to obtain a
Reed–Solomon codeword. This is the degree step in [BenSassonSudan2008], §6.4, Step 3. -/
theorem evalEval_additiveGraph_mem_reedSolomon [Algebra (ZMod 2) F] {k : ℕ}
    (v : Fin k → F) (hk : 5 ≤ k) (Q : F[X][Y])
    (hcoeff : ∀ i, (Q.coeff i).degree < ↑(2 ^ (k / 2) : ℕ))
    (hdegree : Q.degree < ↑(2 ^ (k - k / 2) / 8 : ℕ)) :
    let q := (reedSolomonSplitOfBasis v hk).vertical
    ∀ S : Set F, (fun z : S => Q.evalEval (z : F) (q.eval (z : F))) ∈
      reedSolomon Subtype.val (2 ^ k / 8) := by
  intro q S
  let b : Fin (k / 2) → F := fun j => v (Fin.castLE (by omega) j)
  have hq : q.natDegree = 2 ^ (k / 2) := natDegree_subspacePoly b
  have hpos : 0 < q.natDegree := hq ▸ Nat.two_pow_pos _
  have hqne : q ≠ 0 := ne_zero_of_degree_gt (natDegree_pos_iff_degree_pos.mp hpos)
  refine mem_reedSolomon.2 ⟨Q.eval q, ?_, funext fun z => (evalEval_on_graph Q q z).symm⟩
  rw [two_pow_div_eight_eq hk, ← hq]
  apply (degree_eval_lt_mul_iff hpos Q ?_ _).2 hdegree
  simpa only [degree_eq_natDegree hqne, hq] using hcoeff

/-- A table on a product set whose rows and columns are Reed–Solomon codewords is the
evaluation of one polynomial with both degree cutoffs. Interpolate from a set of `a`
columns, each represented by a polynomial of degree below `b`. -/
theorem exists_bivariate_of_reedSolomon_rows_columns (A B : Finset F) (a b : ℕ)
    (ha : a ≤ A.card) (table : F → F → F)
    (hrow : ∀ y : B, (fun x : A => table x y) ∈ reedSolomon Subtype.val a)
    (hcol : ∀ x : A, (fun y : B => table x y) ∈ reedSolomon Subtype.val b) :
    ∃ Q : F[X][Y], (∀ i, (Q.coeff i).degree < ↑a) ∧ Q.degree < ↑b ∧
      ∀ x ∈ A, ∀ y ∈ B, Q.evalEval x y = table x y := by
  classical
  obtain ⟨S, hSA, hcard⟩ := Finset.exists_subset_card_eq ha
  have hid : Set.InjOn (id : F → F) S := fun _ _ _ _ h => h
  choose col hcolDegree hcolEval using fun x => mem_reedSolomon.mp (hcol x)
  let P (x : F) : F[X] := if hx : x ∈ A then col ⟨x, hx⟩ else 0
  let Q : F[X][Y] := ∑ x ∈ S, C (Lagrange.basis S id x) * (P x).map C
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_map, Nat.cast_withBot]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe a)).2 ?_)
    intro x hx
    rw [← hcard]
    exact ((degree_mul_le _ _).trans (add_le_of_nonpos_right degree_C_le)).trans_lt
      (by
        rw [Lagrange.degree_basis hid hx, Nat.cast_withBot, WithBot.coe_lt_coe]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨x, hx⟩) Nat.zero_lt_one)
  · unfold Q
    rw [Nat.cast_withBot]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe b)).2 ?_)
    intro x hx
    apply ((degree_mul_le _ _).trans (add_le_of_nonpos_left degree_C_le)).trans_lt
    apply degree_map_le.trans_lt
    simpa only [P, dite_eq_left (hSA hx), Nat.cast_withBot] using hcolDegree ⟨x, hSA hx⟩
  · intro x hx y hy
    obtain ⟨row, hdegree, heval⟩ := mem_reedSolomon.mp (hrow ⟨y, hy⟩)
    have hrowEq : row = Lagrange.interpolate S id (fun i => (P i).eval y) := by
      apply Lagrange.eq_interpolate_of_eval_eq _ hid (hcard.symm ▸ hdegree)
      intro i hi
      rw [show P i = col ⟨i, hSA hi⟩ from dite_eq_left (hSA hi)]
      exact (congrFun heval ⟨i, hSA hi⟩).trans (congrFun (hcolEval ⟨i, hSA hi⟩) ⟨y, hy⟩).symm
    have hQrow : Q.eval (C y) = row := by
      rw [hrowEq, Lagrange.interpolate_apply]
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_map_apply, mul_comm]
    rw [evalEval, hQrow]
    exact congrFun heval ⟨x, hx⟩

end Cslib.PCP
