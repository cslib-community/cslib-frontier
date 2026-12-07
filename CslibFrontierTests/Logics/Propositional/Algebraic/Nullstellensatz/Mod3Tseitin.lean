/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Mod3Tseitin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for `Mod3Tseitin`

Exercises the public definitions and theorems of
`CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Mod3Tseitin` from a strict `module`
client on a 2-vertex, 1-edge graph and at `n = 2` for the all-field universal CNF.
-/

public section

namespace CslibFrontierTests.Logics.Propositional.Algebraic.Nullstellensatz.Mod3Tseitin

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic Finset

/-- Two-vertex, one-edge test multigraph on `Fin 2`. -/
def sampleEnds : Fin 1 → Sym2 (Fin 2) := fun _ => s((0 : Fin 2), 1)

/-- Vertex charge on `Fin 2` with nonzero total charge `1`. -/
def sampleCharge : Fin 2 → ZMod 3 := fun v => if v = 0 then 1 else 0

example :
    CNF.mod3IncSign sampleEnds 1 0 = -CNF.mod3IncSign sampleEnds 0 0 ∧
      ∑ v : Fin 2, CNF.mod3IncSign sampleEnds v 0 = 0 :=
  ⟨CNF.mod3IncSign_other_eq_neg (by decide) (by simp [sampleEnds]) (by simp [sampleEnds]),
    CNF.sum_mod3IncSign_eq_zero sampleEnds 0⟩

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
  have hne : CNF.mod3IncSign sampleEnds 0 0 ≠ 0 :=
    (CNF.mod3IncSign_ne_zero_iff sampleEnds 0 0).2
      (Multigraph.mem_incidence.2 ⟨by simp [sampleEnds], by simp [sampleEnds]⟩)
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
