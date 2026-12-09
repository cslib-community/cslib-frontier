/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.Expander.RamanujanBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Plain-`import` Client Tests for `RamanujanBridge`

Exercises the pure-1P spectral expander bridge uniting Alon–Boppana, MSS bipartite Ramanujan
families, Cheeger `edgeExpansion`, bipartite expander mixing, balanced cuts, and Tseitin parity
systems using plain `import` (no `import all`):

1. **Concrete `d = 3` witness (`K_{3,3}`):** `IsRamanujan`, exact `λ₂ = 0`, strict spectral gap
   `2 √2 < 3`, `σ₂ < 1`, `λ₂ < 1`, Cheeger `edgeExpansion > 1 / 12`, connectedness, balanced-cut
   lower bound, exact incidence degree `= 3`, bipartite expander mixing, independent-set bound,
   and odd-charge Tseitin unsatisfiability + proper-subsystem satisfiability.
2. **Concrete `d = 2` Alon–Boppana volume witness (`C_{16}`):** discharges `|D| ^ 4 ≤ |V|`
   (`16 ≤ 16`) via `alonBoppana_secondEigenvalue_ge_of_pow_le`, certifying `1 ≤ 2 * λ₂(C_{16})`.
3. **Disconnected failing control (`K_{3,3} ⊔ K_{3,3}`):** `3`-regular and bipartite yet
   disconnected, hence `¬ IsRamanujan` directly via `connected_toSimpleGraph_of_isRamanujan`.
4. **Concrete `d = 4` Ramanujan family (`N₀ = 100`):** instantiates
   `exists_ramanujan_family_edgeExpansion`, `exists_ramanujan_simpleGraph_family`, and
   `one_div_four_lt_edgeExpansion_of_isRamanujan`.
5. **Two-sided Alon–Boppana ↔ MSS sandwich & exact optimality limit:** instantiates
   `ramanujanTower_alonBoppana_sandwich_log` (`d = 3`, `r = 11`) and `Tendsto` optimality limits
   for both `secondEigenvalue` and `nontrivialSingularValue` (`d = 3` and `d = 4`).
6. **Constant-degree Ramanujan Tseitin family:** instantiates `ramanujan_tseitin_unsat_family`
   at `d = 3, N₀ = 10` and `d = 4, N₀ = 20`.
7. **Standard-axiom guards (`#print axioms`)** verifying only `propext`, `Classical.choice`, and
   `Quot.sound`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.Expander.RamanujanBridge

open Finset Filter Cslib Cslib.RotationMap Cslib.BipartiteRotationMap Cslib.BipartiteRamanujan
open scoped BigOperators Topology

/-! ### 1. Concrete `d = 3` Witness (`K_{3,3}`) -/

private def k33Bipartite : BipartiteRotationMap (Fin 3) (Fin 3) (Fin 3) where
  toRight := Equiv.prodComm (Fin 3) (Fin 3)

private theorem k33Bipartite_isSimple : k33Bipartite.toRotationMap.IsSimple :=
  ⟨by decide, by decide⟩

private theorem k33Bipartite_nontrivialSingularValue :
    k33Bipartite.nontrivialSingularValue = 0 := by
  refine le_antisymm ((k33Bipartite.nontrivialSingularValue_le_iff le_rfl).2 fun g hg => ?_)
    k33Bipartite.nontrivialSingularValue_nonneg
  have hw : ∀ u : Fin 3, k33Bipartite.walkLeft g u = 0 := fun _ => hg
  simp [hw]

private theorem k33Bipartite_isRamanujan : IsRamanujan k33Bipartite := by
  rw [IsRamanujan, k33Bipartite_nontrivialSingularValue]
  positivity

/-- Concrete `K_{3,3}` witness exercising strict spectral gap, Cheeger `edgeExpansion > 1 / 12`,
connectedness, exact incidence degree `3`, bipartite mixing, and Tseitin unsatisfiability. -/
example :
    k33Bipartite.toRotationMap.secondEigenvalue = 0 ∧
    2 * Real.sqrt ((3 : ℕ) - 1) < (3 : ℕ) ∧
    k33Bipartite.nontrivialSingularValue < 1 ∧
    k33Bipartite.toRotationMap.secondEigenvalue < 1 ∧
    (1 : ℝ) / 12 < k33Bipartite.toRotationMap.edgeExpansion ∧
    k33Bipartite.toRotationMap.toSimpleGraph.Connected ∧
    (∀ v, #(Cslib.Multigraph.incidence k33Bipartite.toRotationMap.edgeEnds v) = 3) ∧
    |(#(k33Bipartite.interedges ({0} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))) : ℝ) -
        3 * 1 * 2 / 3| ≤ 2 * Real.sqrt 2 * Real.sqrt (1 * 2) ∧
    (∀ a, ¬ (Cslib.Logic.PL.ParitySystem.tseitin k33Bipartite.toRotationMap.edgeEnds
        (fun v => decide (v = Sum.inl 0))).Holds a) := by
  have h2 : k33Bipartite.toRotationMap.secondEigenvalue = 0 := by
    rw [secondEigenvalue_toRotationMap_eq_nontrivialSingularValue,
      k33Bipartite_nontrivialSingularValue]
  have hodd : Cslib.parityOn (univ : Finset (Fin 3 ⊕ Fin 3))
      (fun v => decide (v = Sum.inl 0)) = true := by decide
  have hmix := abs_card_interedges_sub_le_mul_sqrt_of_isRamanujan k33Bipartite_isRamanujan
    ({0} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))
  have hmix' :
      |(#(k33Bipartite.interedges ({0} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))) : ℝ) -
          3 * 1 * 2 / 3| ≤ 2 * Real.sqrt 2 * Real.sqrt (1 * 2) := by
    have hcard0 : #({0} : Finset (Fin 3)) = 1 := by decide
    have hcard01 : #({0, 1} : Finset (Fin 3)) = 2 := by decide
    rw [Fintype.card_fin, hcard0, hcard01] at hmix
    simpa only [Nat.cast_ofNat, Nat.cast_one, show (3 : ℝ) - 1 = 2 by norm_num] using hmix
  have htseitin := (ramanujan_tseitin_properties (by decide) k33Bipartite_isRamanujan hodd).2.2.2.1
  refine ⟨h2, two_mul_sqrt_sub_one_lt (by decide),
    nontrivialSingularValue_lt_one_of_isRamanujan (by decide) k33Bipartite_isRamanujan,
    secondEigenvalue_toRotationMap_lt_one_of_isRamanujan (by decide) k33Bipartite_isRamanujan,
    one_div_twelve_lt_edgeExpansion_of_isRamanujan (by decide) k33Bipartite_isRamanujan,
    connected_toSimpleGraph_of_isRamanujan (by decide) k33Bipartite_isRamanujan,
    fun v => by simpa only [Fintype.card_fin] using
      card_incidence_edgeEnds_of_isSimple k33Bipartite_isSimple v,
    hmix', htseitin⟩

/-! ### 2. Concrete Alon–Boppana Volume Witness (`C_{16}`, `d = 2, k = 0`) & `C_6` Zero-Interedge -/

private def c6ToRight : Fin 3 × Fin 2 ≃ Fin 3 × Fin 2 where
  toFun p := if p.2 = 0 then (p.1, 0) else (p.1 + 1, 1)
  invFun q := if q.2 = 0 then (q.1, 0) else (q.1 - 1, 1)
  left_inv p := by rcases p with ⟨u, i⟩; fin_cases i <;> simp
  right_inv q := by rcases q with ⟨v, j⟩; fin_cases j <;> simp

private def c6Bipartite : BipartiteRotationMap (Fin 3) (Fin 3) (Fin 2) where
  toRight := c6ToRight

/-- Concrete non-empty zero-interedge (`U = {0}, W = {2}`) check of
`mul_card_le_of_isRamanujan_of_interedges_empty` on `C_6`. -/
example :
    (Fintype.card (Fin 2) : ℝ) ^ 2 * (#({0} : Finset (Fin 3)) : ℝ) *
        (#({2} : Finset (Fin 3)) : ℝ) ≤
      4 * ((Fintype.card (Fin 2) : ℝ) - 1) * (Fintype.card (Fin 3) : ℝ) ^ 2 := by
  have hram : IsRamanujan c6Bipartite := by
    rw [isRamanujan_iff_secondEigenvalue_le, Fintype.card_fin]
    have h1 : 2 * Real.sqrt (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1]
    exact c6Bipartite.toRotationMap.secondEigenvalue_le_one
  exact mul_card_le_of_isRamanujan_of_interedges_empty hram (by decide)

private def cycle16Rot : RotationMap (ZMod 16) (Fin 2) where
  rot p := if p.2 = 0 then (p.1 + 1, 1) else (p.1 - 1, 0)
  rot_involutive p := by
    rcases p with ⟨v, i⟩
    fin_cases i <;> simp

/-- Concrete `C_{16}` (`d = 2`, `|V| = 16 = 2 ^ 4`) witness discharging
`alonBoppana_secondEigenvalue_ge_of_pow_le` at `k = 0`, proving `1 ≤ 2 * λ₂(C_{16})`. -/
example : (1 : ℝ) ≤ 2 * cycle16Rot.secondEigenvalue := by
  have hab := cycle16Rot.alonBoppana_secondEigenvalue_ge_of_pow_le (by decide) 0 (by decide)
  rw [Fintype.card_fin] at hab
  have hsqrt : Real.sqrt ((2 : ℝ) - 1) = 1 := by norm_num
  simpa only [Nat.cast_ofNat, Nat.cast_zero, zero_add, div_one, hsqrt] using by
    linarith

/-! ### 3. Disconnected Failing Control (`K_{3,3} ⊔ K_{3,3}`) -/

private def k33Disjoint : BipartiteRotationMap (Fin 2 × Fin 3) (Fin 2 × Fin 3) (Fin 3) where
  toRight :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }

/-- Disconnected `3`-regular bipartite graph fails `IsRamanujan` directly via
`connected_toSimpleGraph_of_isRamanujan`. -/
example : ¬ IsRamanujan k33Disjoint := by
  intro hram
  have hconn := connected_toSimpleGraph_of_isRamanujan (by decide) hram
  have hreach := hconn (Sum.inl (0, 0)) (Sum.inl (1, 0))
  have hcomp : ∀ u v : (Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3),
      k33Disjoint.toRotationMap.toSimpleGraph.Adj u v →
        Sum.elim Prod.fst Prod.fst u = Sum.elim Prod.fst Prod.fst v := by
    rintro (⟨b, i⟩ | ⟨b, i⟩) (⟨b', j⟩ | ⟨b', j⟩) ⟨_, k, hk⟩ <;>
      simp only [RotationMap.neighbor, BipartiteRotationMap.toRotationMap, k33Disjoint,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr] at hk ⊢
    · cases hk
    · cases hk; rfl
    · cases hk; rfl
    · cases hk
  obtain ⟨w⟩ := hreach
  have hwalk : ∀ {x y}, k33Disjoint.toRotationMap.toSimpleGraph.Walk x y →
      Sum.elim Prod.fst Prod.fst x = Sum.elim Prod.fst Prod.fst y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hcomp _ _ hadj).trans ih
  have h01 : (0 : Fin 2) = 1 := hwalk w
  exact absurd h01 (by decide)

/-! ### 4. Concrete `d = 4` Ramanujan Family Instantiation (`N₀ = 100`) -/

example :
    ∃ (N : ℕ) (B : BipartiteRotationMap (Fin N) (Fin N) (Fin 4)),
      100 ≤ 2 * N ∧
      B.toRotationMap.IsSimple ∧
      B.toRotationMap.toSimpleGraph.Connected ∧
      IsRamanujan B ∧
      (1 : ℝ) / 4 < B.toRotationMap.edgeExpansion ∧
      ((4 : ℝ) - 2 * Real.sqrt 3) * ((2 * N : ℕ) : ℝ) / 6 ≤
        Cslib.Multigraph.minBalancedCut B.toRotationMap.edgeEnds := by
  obtain ⟨N, B, hNpos, hN0, hsimp, hconn, hram, -, -, hcut, -⟩ :=
    exists_ramanujan_family_edgeExpansion (d := 4) (by decide) 100
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hNpos
  refine ⟨N, B, hN0, hsimp, hconn, hram,
    one_div_four_lt_edgeExpansion_of_isRamanujan (by decide) hram, ?_⟩
  simpa only [Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] using hcut

example :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (R : RotationMap (Fin n) (Fin 4)),
      100 ≤ n ∧ G.IsRegularOfDegree 4 ∧ G.Connected ∧
      Cslib.Ramanujan.IsRamanujanBipartite G 4 ∧
      (4 : ℝ) * R.secondEigenvalue < 2 * Real.sqrt 3 ∧
      ((4 : ℝ) - 2 * Real.sqrt 3) / 2 ≤ R.edgeExpansion := by
  obtain ⟨n, G, hdec, R, hn, -, -, hreg, hconn, hbip, hlam, hcheeg, -⟩ :=
    exists_ramanujan_simpleGraph_family (d := 4) (by decide) 100
  exact ⟨n, G, hdec, R, hn, hreg, hconn, hbip,
    by simpa only [Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] using hlam,
    by simpa only [Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] using hcheeg⟩

/-! ### 5. Two-Sided Alon–Boppana ↔ MSS Sandwich & Exact Optimality Limit -/

example :
    2 * Real.sqrt 2 - 4 * (2 * Real.sqrt 2 - 1) / Real.logb 3 ((2 * (3 * 2 ^ 11) : ℕ) : ℝ) ≤
      (3 : ℝ) * (ramanujanTower 3 (by decide) 11).toRotationMap.secondEigenvalue ∧
    (3 : ℝ) * (ramanujanTower 3 (by decide) 11).toRotationMap.secondEigenvalue <
      2 * Real.sqrt 2 := by
  have h := ramanujanTower_alonBoppana_sandwich_log (d := 3) (by decide) (r := 11) (by decide)
  simpa only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] using h

example :
    Tendsto (fun r => (3 : ℝ) * (ramanujanTower 3 (by decide) r).toRotationMap.secondEigenvalue)
      atTop (nhds (2 * Real.sqrt 2)) ∧
    Tendsto (fun r => (4 : ℝ) * (ramanujanTower 4 (by decide) r).nontrivialSingularValue)
      atTop (nhds (2 * Real.sqrt 3)) :=
  ⟨by simpa only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] using
      tendsto_mul_secondEigenvalue_ramanujanTower (d := 3) (by decide),
   by simpa only [Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] using
      tendsto_mul_nontrivialSingularValue_ramanujanTower (d := 4) (by decide)⟩

/-! ### 6. Constant-Degree Ramanujan Tseitin Family Instantiation -/

example :
    ∃ (N : ℕ) (B : BipartiteRotationMap (Fin N) (Fin N) (Fin 3)) (χ : Fin N ⊕ Fin N → Bool),
      10 ≤ 2 * N ∧
      (∀ v, #(Cslib.Multigraph.incidence B.toRotationMap.edgeEnds v) = 3) ∧
      (∀ a, ¬ (Cslib.Logic.PL.ParitySystem.tseitin B.toRotationMap.edgeEnds χ).Holds a) ∧
      (∀ S : Finset (Fin N ⊕ Fin N), S ≠ univ →
        ∃ σ, ∀ v ∈ S,
          Cslib.parityOn (Cslib.Multigraph.incidence B.toRotationMap.edgeEnds v) σ = χ v) := by
  obtain ⟨N, B, χ, -, hN0, -, -, -, -, hdeg, -, hunsat, hprop, -⟩ :=
    ramanujan_tseitin_unsat_family (d := 3) (by decide) 10
  exact ⟨N, B, χ, hN0, hdeg, hunsat, hprop⟩

example :
    ∃ (N : ℕ) (B : BipartiteRotationMap (Fin N) (Fin N) (Fin 4)) (χ : Fin N ⊕ Fin N → Bool),
      20 ≤ 2 * N ∧
      (∀ v, #(Cslib.Multigraph.incidence B.toRotationMap.edgeEnds v) = 4) ∧
      (∀ a, ¬ (Cslib.Logic.PL.ParitySystem.tseitin B.toRotationMap.edgeEnds χ).Holds a) ∧
      (∀ S : Finset (Fin N ⊕ Fin N), 2 * N ≤ 3 * #S → 3 * #S ≤ 4 * N →
        ((4 : ℝ) - 2 * Real.sqrt 3) * ((2 * N : ℕ) : ℝ) / 6 ≤
          #(Cslib.Multigraph.edgeCut B.toRotationMap.edgeEnds S)) := by
  obtain ⟨N, B, χ, -, hN0, -, -, -, -, hdeg, -, hunsat, -, hbal⟩ :=
    ramanujan_tseitin_unsat_family (d := 4) (by decide) 20
  refine ⟨N, B, χ, hN0, hdeg, hunsat, fun S h1 h2 => ?_⟩
  simpa only [Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] using hbal S h1 h2

/-! ### 7. Standard-Axiom Guards (`std-3` only) -/

/--
info: 'Cslib.RotationMap.alonBoppana_secondEigenvalue_ge_of_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RotationMap.alonBoppana_secondEigenvalue_ge_of_pow_le

/--
info: 'Cslib.RotationMap.alonBoppana_secondEigenvalue_ge_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RotationMap.alonBoppana_secondEigenvalue_ge_log

/--
info: 'Cslib.BipartiteRamanujan.le_edgeExpansion_of_isRamanujan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.le_edgeExpansion_of_isRamanujan

/--
info: 'Cslib.BipartiteRamanujan.connected_toSimpleGraph_of_isRamanujan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.connected_toSimpleGraph_of_isRamanujan

/--
info: 'Cslib.BipartiteRamanujan.tendsto_mul_secondEigenvalue_ramanujanTower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.tendsto_mul_secondEigenvalue_ramanujanTower

/--
info: 'Cslib.BipartiteRamanujan.exists_ramanujan_family_edgeExpansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.exists_ramanujan_family_edgeExpansion

/--
info: 'Cslib.BipartiteRamanujan.exists_ramanujan_simpleGraph_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.exists_ramanujan_simpleGraph_family

/--
info: 'Cslib.BipartiteRamanujan.ramanujan_tseitin_unsat_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BipartiteRamanujan.ramanujan_tseitin_unsat_family

end CslibFrontierTests.Foundations.Combinatorics.Expander.RamanujanBridge
