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
import CslibFrontier.Foundations.RingTheory.Polynomial.BivariateDegreeSplitting
import Mathlib.FieldTheory.Finiteness

/-!
# Reed–Solomon rows and columns extending a word

A polynomial of degree below `q.natDegree * k` admits a bivariate evaluation table
that agrees with its evaluations on the graph of `q`. Its rows have degree below
`q.natDegree` and its columns have degree below `k`. The rows and columns can be
restricted to different evaluation sets. For the basis split in the additive
recursion, the table gives codewords at the cutoffs derived from the domain sizes.

This is the construction of the honest evaluation table in the proof of
[BenSassonSudan2008], Proposition 6.10, using the degree bounds in (6.7).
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

/-- A polynomial of degree below `q.natDegree * k` extends along the graph of a positive-degree
`q` to a table with Reed–Solomon rows of degree cutoff `q.natDegree` and columns of degree
cutoff `k`. The row and column evaluation sets can vary with their respective coordinates. -/
theorem exists_reedSolomon_rows_columns (p q : F[X]) (hq : 0 < q.natDegree) {k : ℕ}
    (hp : p.natDegree < q.natDegree * k) (rowPoints columnPoints : F → Set F) :
    ∃ table : F → F → F,
      (∀ z, table z (q.eval z) = p.eval z) ∧
      (∀ y, (fun x : rowPoints y => table x y) ∈ reedSolomon Subtype.val q.natDegree) ∧
      (∀ x, (fun y : columnPoints x => table x y) ∈ reedSolomon Subtype.val k) := by
  obtain ⟨Q, ⟨heval, hdegree, hcoeff⟩, _⟩ := existsUnique_eval_eq_of_natDegree_pos hq p
  have hqne : q ≠ 0 := ne_zero_of_degree_gt (natDegree_pos_iff_degree_pos.mp hq)
  have hrow (i : ℕ) : (Q.coeff i).degree < q.natDegree := by
    rw [← degree_eq_natDegree hqne]
    exact hcoeff i
  have hcolumn : Q.natDegree < k :=
    hdegree ▸ (Nat.div_lt_iff_lt_mul hq).2 (by simpa only [Nat.mul_comm] using hp)
  refine ⟨fun x y => Q.evalEval x y, ?_, ?_, ?_⟩
  · intro z
    calc
      Q.evalEval z (q.eval z) = (Q.eval q).eval z := by
        rw [← eval₂_evalRingHom]
        change Q.eval₂ (evalRingHom z) (q.eval z) =
          evalRingHom z (Q.eval₂ (RingHom.id _) q)
        rw [hom_eval₂, RingHom.comp_id]
        rfl
      _ = p.eval z := congrArg (eval z) heval
  · intro y
    exact eval_mem_reedSolomon Subtype.val (degree_eval_C_lt_of_coeff_degree_lt Q y hrow)
  · intro x
    refine mem_reedSolomon.2 ⟨Q.map (evalRingHom x), ?_, ?_⟩
    · exact (degree_map_le.trans degree_le_natDegree).trans_lt
        (WithBot.coe_lt_coe.mpr hcolumn)
    · funext y
      exact map_evalRingHom_eval x y Q

/-- The honest table for the additive Reed–Solomon recursion. On the original graph
it agrees with the input polynomial, and each recursive row or column is a codeword
at the cutoff given by one eighth of the corresponding domain size. This is the
table construction in the proof of [BenSassonSudan2008], Proposition 6.10. -/
theorem exists_additive_reedSolomon_recursive_table [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 7 ≤ k)
    (p : F[X]) (hp : p.natDegree < 2 ^ k / 8) :
    let cut : Fin k := ⟨k / 2, by omega⟩
    let extra : Fin k := ⟨k / 2 + 2, by omega⟩
    let b : Fin (k / 2) → F := fun j => v (Fin.castLE (by omega) j)
    let V := Submodule.span (ZMod 2) (v '' (Finset.Ici cut : Set (Fin k)))
    let W := Submodule.span (ZMod 2) (v '' (Finset.Iio extra : Set (Fin k)))
    let q := subspacePoly b
    let rows := reedSolomonRowSpace W (v extra)
    let columns := V.map (isLinearized_subspacePoly b).toLinearMap
    ∃ table : F → F → F,
      (∀ z ∈ Submodule.span (ZMod 2) (Set.range v), table z (q.eval z) = p.eval z) ∧
      (∀ label ∈ V, (fun x : rows label => table x (q.eval label)) ∈
        reedSolomon Subtype.val (Nat.card (rows label) / 8)) ∧
      (∀ x ∈ W, (fun y : columns => table x y) ∈
        reedSolomon Subtype.val (Nat.card columns / 8)) := by
  intro cut extra b V W q rows columns
  obtain ⟨_, _, hrowPoints, _, hrows, hcolumns⟩ :=
    reedSolomon_row_column_domains_of_basis v hv (by omega)
  have hq : q.natDegree = 2 ^ (k / 2) := natDegree_subspacePoly b
  have hdiv : 2 ^ k / 8 = q.natDegree * (2 ^ (k - k / 2) / 8) := by
    have hsplit : k / 2 + (k - k / 2) = k := by omega
    have hdvd : 8 ∣ 2 ^ (k - k / 2) := Nat.pow_dvd_pow 2 (by omega : 3 ≤ k - k / 2)
    rw [hq, ← Nat.mul_div_assoc _ hdvd, ← pow_add, hsplit]
  have hpos : 0 < q.natDegree := hq ▸ Nat.two_pow_pos _
  let domain : Set (F × F) :=
    {pair | ∃ label ∈ V, pair.1 ∈ rows label ∧ pair.2 = q.eval label}
  let rowPoints : F → Set F := fun y => {x | (x, y) ∈ domain}
  obtain ⟨table, hagree, hrow, hcol⟩ :=
    exists_reedSolomon_rows_columns p q hpos (hdiv ▸ hp) rowPoints (fun _ => columns)
  refine ⟨table, fun z _ => hagree z, ?_, ?_⟩
  · intro label hlabel
    have hpoints : rowPoints (q.eval label) = (rows label : Set F) :=
      hrowPoints label hlabel
    have hcutoff : Nat.card (rows label) / 8 = q.natDegree := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hrows label, Nat.card_eq_fintype_card,
        ZMod.card, pow_add, show (2 : ℕ) ^ 3 = 8 by decide,
        Nat.mul_div_cancel _ (by decide : 0 < 8), hq]
    rw [hcutoff]
    have hs := hrow (q.eval label)
    rw [hpoints] at hs
    exact hs
  · intro x _
    have hcutoff : Nat.card columns = 2 ^ (k - k / 2) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hcolumns, Nat.card_eq_fintype_card,
        ZMod.card]
    rw [hcutoff]
    exact hcol x

end Cslib.PCP
