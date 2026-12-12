/-
Copyright (c) 2026 Samuel Schlesinger, Swarat Chaudhuri, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.CNF.ModQIncidence
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Lonely
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Mod3Tseitin
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.UnitSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for Nullstellensatz lower bounds and unit-multiplier combinations -/

set_option linter.privateModule false

/-! ## Logics/Propositional/Algebraic/Nullstellensatz/Lonely.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.Lonely

open Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-- Concrete edge symmetry, incidence, and 1-edge matching on $K_3$ (`m = 1`). -/
example :
    let e01 : LonelyVar 1 := lonelyEdge (0 : Fin 3) 1 (by decide)
    e01 = lonelyEdge 1 0 (by decide) ∧
      e01 ∈ incidentEdges 1 0 ∧
      IsMatching ({e01} : Finset (LonelyVar 1)) ∧
      (coveredVerts ({e01} : Finset (LonelyVar 1))).card = 2 ∧
      (2 : Fin 3) ∉ coveredVerts ({e01} : Finset (LonelyVar 1)) := by
  intro e01
  have hm : IsMatching ({e01} : Finset (LonelyVar 1)) := by
    intro a ha b hb _ _ _
    simp only [Finset.mem_singleton] at ha hb
    rw [ha, hb]
  refine ⟨lonelyEdge_comm (by decide), lonelyEdge_mem_incidentEdges (by decide), hm,
    by simpa using card_coveredVerts_of_isMatching hm, ?_⟩
  rw [mem_coveredVerts]
  rintro ⟨e, he, hmem⟩
  rw [Finset.mem_singleton] at he
  subst he
  exact absurd hmem (by decide)

/-- Two edges sharing vertex `0` in $K_3$ fail `IsMatching`, and `lonelyConstraints 1 ℤ` has no
Boolean solution. -/
example (x : LonelyVar 1 → Bool) :
    ¬ IsMatching ({lonelyEdge (0 : Fin 3) 1 (by decide),
        lonelyEdge (0 : Fin 3) 2 (by decide)} : Finset (LonelyVar 1)) ∧
      ¬ IsBoolSolution (lonelyConstraints 1 ℤ) x := by
  refine ⟨?_, not_isBoolSolution_lonelyConstraints x⟩
  intro hm
  have heq := hm _ (Finset.mem_insert_self _ _) _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (0 : Fin 3)
    (mem_incidentEdges.mp (lonelyEdge_mem_incidentEdges (by decide)))
    (mem_incidentEdges.mp (lonelyEdge_mem_incidentEdges (by decide)))
  exact absurd heq (by decide)

/-- Tight Nullstellensatz degree bounds for `m = 1` over `ℚ` and `m = 2` over `ℤ`. -/
example :
    NS.RefutableInDegree (lonelyPolys 1 ℚ) 2 ∧
      ¬ NS.RefutableInDegree (lonelyPolys 1 ℚ) 1 ∧
      NS.RefutableInDegree (lonelyPolys 2 ℤ) 3 ∧
      ¬ NS.RefutableInDegree (lonelyPolys 2 ℤ) 2 := by
  have h1 : ((2 ^ 1 * (1 : ℕ).factorial : ℕ) : ℚ) ≠ 0 := by norm_num
  have h2 : ((2 ^ 2 * (2 : ℕ).factorial : ℕ) : ℤ) ≠ 0 := by norm_num
  refine ⟨(NS.refutableInDegree_lonelyPolys_iff (m := 1) (d := 2) (R := ℚ) le_rfl h1).mpr le_rfl,
    ?_, (NS.refutableInDegree_lonelyPolys_iff (m := 2) (d := 3) (R := ℤ) (by omega) h2).mpr le_rfl,
    ?_⟩
  · rw [NS.refutableInDegree_lonelyPolys_iff (m := 1) (d := 1) (R := ℚ) le_rfl h1]
    omega
  · rw [NS.refutableInDegree_lonelyPolys_iff (m := 2) (d := 2) (R := ℤ) (by omega) h2]
    omega

end CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.Lonely
end

/-! ## Logics/Propositional/Algebraic/Nullstellensatz/Mod3Tseitin.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.Mod3Tseitin

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic Finset

/-- Two-vertex, one-edge test multigraph on `Fin 2`. -/
def sampleEnds : Fin 1 → Sym2 (Fin 2) := fun _ => s((0 : Fin 2), 1)

/-- Vertex charge on `Fin 2` with nonzero total charge `1`. -/
def sampleCharge : Fin 2 → ZMod 3 := fun v => if v = 0 then 1 else 0

/-- External `module` transparency check: `CNF.mod3TseitinFormula` unfolds definitionally through
ordinary imports without `import all`. -/
example :
    CNF.mod3TseitinFormula sampleEnds sampleCharge =
      ((univ : Finset (Fin 1)).toList.map fun e =>
        Clause.exclude ({(e, 0), (e, 1)} : Finset (Fin 1 × Fin 2)) (fun _ => true)) ++
      ((univ : Finset (Fin 2)).toList.flatMap fun v =>
        let inc := Multigraph.incidence sampleEnds v
        let bad : Finset (inc → ZMod 3) :=
          univ.filter fun b =>
            ∑ e : inc, modQIncSign 3 sampleEnds v e.val * b e ≠ sampleCharge v
        bad.toList.map fun b =>
          Clause.exclude (inc ×ˢ (univ : Finset (Fin 2))) fun p =>
            if p.2 = 0 then decide ((if h : p.1 ∈ inc then b ⟨p.1, h⟩ else 0) = 1)
            else decide ((if h : p.1 ∈ inc then b ⟨p.1, h⟩ else 0) = 2)) :=
  rfl

/-- External `module` clause inspection and semantics: the exclusivity 2-clause for edge `0`
belongs to `CNF.mod3TseitinFormula`, the zero-charge formula is satisfied by all-`false` and
refuted by `(true, true)`, and the nonzero-charge formula is refuted by all-`false`. -/
example :
    Clause.exclude ({((0 : Fin 1), (0 : Fin 2)), (0, 1)} : Finset (Fin 1 × Fin 2))
        (fun _ => true) ∈ CNF.mod3TseitinFormula sampleEnds (fun _ => 0) ∧
      (CNF.mod3TseitinFormula sampleEnds (fun _ => 0)).eval (fun _ => false) = true ∧
      (CNF.mod3TseitinFormula sampleEnds (fun _ => 0)).eval (fun _ => true) = false ∧
      (CNF.mod3TseitinFormula sampleEnds sampleCharge).eval (fun _ => false) = false := by
  refine ⟨CNF.mem_mod3TseitinFormula.2 (Or.inl ⟨0, rfl⟩), ?_, ?_, ?_⟩
  · rw [CNF.eval_mod3TseitinFormula_eq_true_iff]
    exact ⟨fun _ h => Bool.false_ne_true h.1, fun v => by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, CNF.eval_mod3TseitinFormula_eq_true_iff]
    exact fun h => h.1 0 ⟨rfl, rfl⟩
  · rw [Bool.eq_false_iff, ne_eq, CNF.eval_mod3TseitinFormula_eq_true_iff]
    intro h
    have h0 := h.2 0
    simp [sampleCharge] at h0

example :
    ¬ (CNF.mod3TseitinFormula sampleEnds sampleCharge).Satisfiable ∧
      (CNF.mod3TseitinFormula sampleEnds sampleCharge).length ≤ 7 ∧
      ∀ cl ∈ CNF.mod3TseitinFormula sampleEnds sampleCharge,
        cl.length ≤ 2 ∧ (cl.map Prod.fst).Nodup := by
  have hdeg : ∀ v : Fin 2, #(Multigraph.incidence sampleEnds v) ≤ 1 := fun v =>
    (card_le_univ _).trans_eq (Fintype.card_fin 1)
  refine ⟨CNF.not_satisfiable_mod3TseitinFormula (by decide), ?_, fun cl hcl =>
    ⟨CNF.length_le_of_mem_mod3TseitinFormula le_rfl hdeg hcl,
      CNF.nodup_vars_of_mem_mod3TseitinFormula hcl⟩⟩
  simpa using CNF.length_mod3TseitinFormula_le (χ := sampleCharge) hdeg

example :
    ∃ c ∈ CNF.mod3TseitinFormula sampleEnds sampleCharge,
      (∀ e j pol, ((e, j), pol) ∈ c → e ∈ Multigraph.incidence sampleEnds 0) ∧
        c.eval (fun _ => false) = false := by
  refine CNF.exists_local_falsified_clause_mod3TseitinFormula (fun _ => false) (0 : Fin 2) ?_
  simp [sampleCharge]

example :
    ¬ NS.RefutableInDegree
      ((CNF.mod3TseitinFormula sampleEnds sampleCharge).toBoolPolys ℚ ++
        boolAxioms (Fin 1 × Fin 2) ℚ) 0 := by
  have hconn : (Multigraph.toSimpleGraph sampleEnds).Connected := by
    refine (Multigraph.connected_toSimpleGraph_iff sampleEnds).2 ⟨⟨0⟩, fun S hSne hSuniv => ?_⟩
    have hcard : #S = 1 := by
      have hpos : 0 < #S := card_pos.2 hSne
      have hle : #S ≤ 2 := (card_le_univ S).trans_eq (Fintype.card_fin 2)
      have hlt : #S < 2 := lt_of_le_of_ne hle fun heq =>
        hSuniv (eq_univ_of_card S (heq.trans (Fintype.card_fin 2).symm))
      omega
    obtain ⟨v, hv⟩ := card_eq_one.1 hcard
    subst hv
    refine ⟨0, ?_⟩
    fin_cases v <;> simp [Multigraph.mem_edgeCut, sampleEnds]
  intro href
  have hcut := Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree hconn
    (by decide) (by norm_num : (3 : ℚ) ≠ 0) href
  obtain ⟨S, h1, h2, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut sampleEnds (by decide)
  rw [Fintype.card_fin] at h1 h2
  have hS1 : #S = 1 := by omega
  have hS_ne : S.Nonempty := card_pos.1 (by omega)
  have hS_univ : S ≠ univ := fun h => by simp [h] at hS1
  obtain ⟨e, he⟩ := ((Multigraph.connected_toSimpleGraph_iff sampleEnds).1 hconn).2 S hS_ne hS_univ
  have hpos : 0 < #(Multigraph.edgeCut sampleEnds S) := card_pos.2 ⟨e, he⟩
  have hle : #(Multigraph.edgeCut sampleEnds S) ≤ 0 := Nat.cast_le.1 (hS.trans_le hcut)
  omega

example :
    ∃ m ≤ 721, ∃ φ : CNF (Fin m), ¬ φ.Satisfiable ∧
      ¬ NS.RefutableInDegree (φ.toBoolPolys ℚ ++ boolAxioms (Fin m) ℚ) 0 := by
  obtain ⟨m, hm2, hm, φ, -, -, hunsat, hlb⟩ :=
    CNF.exists_forall_univ_ns_refutableInDegree_le.{0} 2 le_rfl
  refine ⟨m, hm, φ, hunsat, fun href => ?_⟩
  have h0 := hlb ℚ 0 href
  omega

end CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.Mod3Tseitin
end

/-! ## Logics/Propositional/Algebraic/Nullstellensatz/UnitSum.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.UnitSum

open Cslib.Logic.PL MvPolynomial

/-- Unit-multiplier refutation of `[1 - X 0, X 0]` over `ℤ` and preservation of exact size and
degree when appending a quadratic axiom on the right. -/
example :
    let F : List (MvPolynomial (Fin 2) ℤ) := [1 - X 0, X 0]
    let G : List (MvPolynomial (Fin 2) ℤ) := [X 1 ^ 2 - X 1]
    ∃ Q, NS.IsProof (F ++ G) Q 1 ∧ NS.degree (F ++ G) Q ≤ 1 ∧
      NS.size (F ++ G) Q ≤ ∑ i : Fin F.length, (F.get i).support.card := by
  intro F G
  let f : Fin 2 → MvPolynomial (Fin 2) ℤ := fun t => if t = 0 then 1 - X 0 else X 0
  have hf : ∀ t ∈ (Finset.univ : Finset (Fin 2)), f t ∈ F := by
    rintro ⟨_ | _ | n, hn⟩ _
    · simp [F, f]
    · simp [F, f]
    · omega
  have h1X : (1 - X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg, ← neg_one_mul,
      show (-1 : MvPolynomial (Fin 2) ℤ) = C (-1) by rw [map_neg, map_one]]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have hd : ∀ t ∈ (Finset.univ : Finset (Fin 2)), (f t).totalDegree ≤ 1 := by
    rintro ⟨_ | _ | n, hn⟩ _
    · simpa [f] using h1X
    · simp [f]
    · omega
  obtain ⟨P, hP, hPs, hPd⟩ :=
    NS.exists_isProof_of_unit_sum (F := F) Finset.univ f hf hd
  have hsum : (∑ t : Fin 2, f t) = 1 := by
    simp [Fin.sum_univ_two, f]
  rw [hsum] at hP
  obtain ⟨Q, hQ, hQs, hQd⟩ := NS.exists_isProof_append_right (G := G) hP
  exact ⟨Q, hQ, hQd.le.trans hPd, hQs.le.trans hPs⟩

/-- Repeated summands mapping to the same input over `ZMod 2` cancel cleanly (`1 + 1 = 0`), while
keeping the size and degree bounds. -/
example :
    let F : List (MvPolynomial (Fin 1) (ZMod 2)) := [X 0]
    ∃ P, NS.IsProof F P 0 ∧ NS.degree F P ≤ 1 ∧
      NS.size F P ≤ (X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)).support.card := by
  intro F
  let f : Fin 2 → MvPolynomial (Fin 1) (ZMod 2) := fun _ => X 0
  have hf : ∀ t ∈ (Finset.univ : Finset (Fin 2)), f t ∈ F := fun _ _ => by simp [F, f]
  have hd : ∀ t ∈ (Finset.univ : Finset (Fin 2)), (f t).totalDegree ≤ 1 := fun _ _ => by
    simp [f, totalDegree_X]
  obtain ⟨P, hP, hPs, hPd⟩ :=
    NS.exists_isProof_of_unit_sum (F := F) Finset.univ f hf hd
  have hsum : (∑ t : Fin 2, f t) = 0 := by
    simp only [Fin.sum_univ_two, f, ← two_mul]
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero, zero_mul]
  rw [hsum] at hP
  exact ⟨P, hP, hPd, by simpa [F] using hPs⟩

/-- Empty unit sum gives a degree-`0` Nullstellensatz proof of `0` from the empty input list. -/
example :
    ∃ P, NS.IsProof ([] : List (MvPolynomial (Fin 1) ℤ)) P 0 ∧
      NS.size ([] : List (MvPolynomial (Fin 1) ℤ)) P = 0 ∧
      NS.degree ([] : List (MvPolynomial (Fin 1) ℤ)) P = 0 := by
  obtain ⟨P, hP, hPs, hPd⟩ := NS.exists_isProof_of_unit_sum
    (F := ([] : List (MvPolynomial (Fin 1) ℤ))) (∅ : Finset (Fin 1)) (fun _ => 0)
    (fun _ h => absurd h (Finset.notMem_empty _)) (d := 0)
    (fun _ h => absurd h (Finset.notMem_empty _))
  simp only [Finset.sum_empty, List.length_nil, Finset.univ_eq_empty, Nat.le_zero] at hP hPs hPd
  exact ⟨P, hP, hPs, hPd⟩

end CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.UnitSum
end

/-! ## Logics/Propositional/Algebraic/CNF/ModQIncidence.lean (loop vs edge boundary) -/

section
namespace CslibFrontierTests.ModQIncidence

open Cslib Cslib.Logic.PL

private def sampleEnds : Fin 2 → Sym2 (Fin 3)
  | 0 => s((0 : Fin 3), 1)
  | 1 => s((2 : Fin 3), 2)

example : modQIncSign 3 sampleEnds 2 1 = 0 ∧ modQIncSign 3 sampleEnds 2 0 = 0 ∧
    modQIncSign 3 sampleEnds 0 0 ≠ 0 ∧
    modQIncSign 3 sampleEnds 1 0 = -modQIncSign 3 sampleEnds 0 0 := by
  refine ⟨modQIncSign_eq_zero_of_isDiag 3 2 (by simp [sampleEnds]),
    modQIncSign_eq_zero_of_notMem 3 (by simp [sampleEnds]), ?_,
    modQIncSign_other_eq_neg 3 (by decide) (by simp [sampleEnds]) (by simp [sampleEnds])⟩
  rw [modQIncSign_ne_zero_iff (by omega) sampleEnds 0 0, Multigraph.mem_incidence]
  refine ⟨?_, ?_⟩ <;> simp [sampleEnds]

end CslibFrontierTests.ModQIncidence
end
