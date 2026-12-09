/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.Expander.ExplicitRamanujanMaj4
import Mathlib.Tactic.NormNum

/-!
# Checked Non-Vacuity Witnesses, Failing Controls, and Axiom Guards for `ExplicitRamanujanMaj4`

Exercises the flagship declarations in `Cslib.ExplicitRamanujanMaj4` (from both
`CirculantRamanujan` and `ExplicitRamanujanMaj4`) via a plain `module` client (no `import all`):

1. **Simultaneous non-vacuity witnesses** on concrete instances `n = 9, 16, 27, 31` (including the
   exact affine layer permutations `id`, `j ↦ 3j + 1`, `j ↦ 5j + 2` on `ZMod 16`), concrete subset
   discrepancy witnesses, and `4n`-vertex Bilu–Linial `2`-lifts (`64` and `108` vertices).
2. **Family II (`PG(2, q)`) witnesses** for `PG(2, 2)` (`n = 7, d = 3`), `PG(2, 4)` (`n = 21, d = 5`
   odd, jointly Ramanujan), and `PG(2, 5)` (`n = 31, d = 6`).
3. **Matched failing controls** at every sharp boundary (`n = 8` girth-4 violation, `n = 32`
   unsigned non-Ramanujan violation, disconnected double cover of `circ014SimpleGraph 16`, and
   complete bipartite `K_{3, 3}`).
4. **Standard-axiom guards** (`#guard_msgs in #print axioms`) confirming every flagship theorem
   depends exclusively on `[propext, Classical.choice, Quot.sound]`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.Expander.ExplicitRamanujanMaj4

open Cslib.ExplicitRamanujanMaj4 Cslib.BitString Cslib.Circuits.Boolean Finset Matrix
open scoped Matrix.Norms.L2Operator

/-- Affine permutation `j ↦ 3 * j + 1` on `ZMod 16` (`3 * 11 ≡ 1 (mod 16)`). -/
private def affinePerm16A : Equiv.Perm (ZMod 16) where
  toFun j := 3 * j + 1
  invFun j := 11 * (j - 1)
  left_inv j := by
    have h : (11 : ZMod 16) * 3 = 1 := by decide
    calc (11 : ZMod 16) * (3 * j + 1 - 1) = (11 * 3) * j := by ring
      _ = j := by rw [h, one_mul]
  right_inv j := by
    have h : (3 : ZMod 16) * 11 = 1 := by decide
    calc (3 : ZMod 16) * (11 * (j - 1)) + 1 = (3 * 11) * (j - 1) + 1 := by ring
      _ = j := by rw [h, one_mul]; ring

/-- Affine permutation `j ↦ 5 * j + 2` on `ZMod 16` (`5 * 13 ≡ 1 (mod 16)`). -/
private def affinePerm16B : Equiv.Perm (ZMod 16) where
  toFun j := 5 * j + 2
  invFun j := 13 * (j - 2)
  left_inv j := by
    have h : (13 : ZMod 16) * 5 = 1 := by decide
    calc (13 : ZMod 16) * (5 * j + 2 - 2) = (13 * 5) * j := by ring
      _ = j := by rw [h, one_mul]
  right_inv j := by
    have h : (5 : ZMod 16) * 13 = 1 := by decide
    calc (5 : ZMod 16) * (13 * (j - 2)) + 2 = (5 * 13) * (j - 2) + 2 := by ring
      _ = j := by rw [h, one_mul]; ring

/-! ### 1. Simultaneous Non-Vacuity Witnesses (`n = 9, 16, 27, 31`) -/

-- Flagship non-vacuity witness at `n = 16` with affine layer permutations
-- `(id, 3j + 1, 5j + 2)` (`32`-vertex base graph, `64`-vertex `2`-lift, `208` wires, `97` gates).
open Classical in
example :
    let C := ramanujanMaj4Circuit 16 (Equiv.refl _) affinePerm16A affinePerm16B
    C.depthWith Threshold.thresholdCost ≤ 4 ∧
    C.totalFanIn = 208 ∧
    C.size = 97 ∧
    ‖permColsMat (signedCirc014 16) affinePerm16A‖ ≤ Real.sqrt (2179 / 275) ∧
    Real.sqrt (2179 / 275) < 2 * Real.sqrt 2 ∧
    Function.Injective (permColsMat (signedCirc014 16) affinePerm16B).mulVec ∧
    IsBipartiteC4Free (fun i j => circ014Rel 16 i (affinePerm16A j)) ∧
    Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014SimpleGraph 16) 3 ∧
    (circ014SimpleGraph 16).Connected ∧
    Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014TwoLiftGraph 16) 3 ∧
    (circ014TwoLiftGraph 16).Connected ∧
    IsBipartiteC4Free (bipartiteTwoLiftRel (signedCirc014 16)) ∧
    (circ014BipartiteRotation 16).nontrivialSingularValue < 2 * Real.sqrt 2 / 3 ∧
    (1 + Real.sqrt 5) / 2 < (39 / 20 : ℝ) := by
  obtain ⟨hd, hfi, hperm, hlt, hsr, hconn, hsr2, hconn2, hc4_2, hrot, _, _, hphi⟩ :=
    explicit_ramanujan_maj4_family_witness (n := 16) (by omega) (by omega)
      (Equiv.refl _) affinePerm16A affinePerm16B
  have hsize := size_ramanujanMaj4Circuit (n := 16) (Equiv.refl _) affinePerm16A affinePerm16B
  refine ⟨hd, by simpa using hfi, by simpa using hsize, (hperm affinePerm16A).1, hlt,
    (hperm affinePerm16B).2.1, (hperm affinePerm16A).2.2.1, hsr, hconn, hsr2, hconn2, hc4_2,
    hrot, hphi⟩

-- Sharp boundary witnesses at `n = 9` (minimum girth-6 size), `n = 27` (`108`-vertex `2`-lift),
-- and `n = 31` (maximum unsigned Ramanujan size).
open Classical in
example :
    (Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014SimpleGraph 9) 3 ∧
      IsBipartiteC4Free (circ014Rel 9) ∧
      Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014TwoLiftGraph 9) 3) ∧
    (Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014SimpleGraph 27) 3 ∧
      IsBipartiteC4Free (circ014Rel 27) ∧
      Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014TwoLiftGraph 27) 3) ∧
    (Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014SimpleGraph 31) 3 ∧
      IsBipartiteC4Free (circ014Rel 31) ∧
      Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014TwoLiftGraph 31) 3) := by
  have hwitness : ∀ (n : ℕ) [NeZero n], 9 ≤ n → n ≤ 31 →
      Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014SimpleGraph n) 3 ∧
      IsBipartiteC4Free (circ014Rel n) ∧
      Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014TwoLiftGraph n) 3 := by
    intro n _ hn9 hn31
    obtain ⟨_, _, hperm, _, hsr, _, hsr2, _⟩ :=
      explicit_ramanujan_maj4_family_witness (n := n) hn9 hn31
        (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    exact ⟨hsr, (hperm (Equiv.refl _)).2.2.1, hsr2⟩
  exact ⟨hwitness 9 (by omega) (by omega),
    hwitness 27 (by omega) (by omega),
    hwitness 31 (by omega) (by omega)⟩

/-- Concrete spectral discrepancy witness on `U = {0, 1, 2, 5, 9}` and `V = {1, 3, 4, 7, 8, 12}`
inside `ZMod 16` for both the unsigned bipartite rotation map and the signed permuted matrix. -/
example :
    let U : Finset (ZMod 16) := {0, 1, 2, 5, 9}
    let V : Finset (ZMod 16) := {1, 3, 4, 7, 8, 12}
    |(#((circ014BipartiteRotation 16).interedges U V) : ℝ) -
        3 * #U * #V / (16 : ℝ)| ≤
      2 * Real.sqrt 2 * √((#U : ℝ) * #Uᶜ * #V * #Vᶜ) / (16 : ℝ) ∧
    |∑ i ∈ U, ∑ j ∈ V, permColsMat (signedCirc014 16) affinePerm16A i j| ≤
      Real.sqrt (2179 / 275) * Real.sqrt (U.card : ℝ) * Real.sqrt (V.card : ℝ) := by
  intro U V
  refine ⟨?_, abs_sum_sum_permCols_signedCirc014_le affinePerm16A U V⟩
  simpa using circ014BipartiteRotation_discrepancy_le (n := 16) (by omega) U V

/-- Concrete circuit evaluation semantics witness: the explicit `MAJ^4` circuit evaluates exactly
by composing the three signed-circulant layers with a final global majority gate. -/
example (x : Cslib.BitString 9) :
    (ramanujanMaj4Circuit 9 (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)).eval
        Threshold.interpretation x 0 =
      Cslib.majority 9
        (evalRamanujanLayer 9 (Equiv.refl (ZMod 9))
          (evalRamanujanLayer 9 (Equiv.refl (ZMod 9))
            (evalRamanujanLayer 9 (Equiv.refl (ZMod 9)) x))) :=
  eval_ramanujanMaj4Circuit (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) x

-- Concrete subset martingale conservation, PairRestrict coupling floor (`h = 2 ↦ ≥ 4 > 3`),
-- and worst-case spectral ceiling on `S = {0, 1, 4} ⊆ ZMod 16`.
open Classical in
example (x : ZMod 16 → Bool) :
    let S : Finset (ZMod 16) := {0, 1, 4}
    (∑ i : ZMod 16, (∑ j ∈ S, signedCirc014 16 i j * signVal (x j)) ^ 2 ≤
      (2179 / 275 : ℝ) * 3) ∧
    (4 ≤ (univ.filter fun i : ZMod 16 =>
      signedCirc014 16 i 0 * (1 : ℝ) + signedCirc014 16 i 1 * (1 : ℝ) ≠ 0).card) ∧
    (∑ y : ZMod 16 → Bool, ∑ i : ZMod 16, (∑ j ∈ S, signedCirc014 16 i j * signVal (y j)) ^ 2 =
      (2 ^ 16 : ℝ) * (3 * 3)) := by
  intro S
  have hcard : S.card = 3 := by decide
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpair, hmart, _⟩ :=
    explicit_ramanujan_maj4_family_witness (n := 16) (by omega) (by omega)
      (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  refine ⟨by simpa [hcard] using signedCirc014_subset_sqNorm_le S x,
    hpair 0 1 (by decide) 1 1 (by norm_num) (by norm_num),
    by simpa [hcard] using hmart S⟩

/-! ### 2. Concrete Family II (`PG(2, q)`) Witnesses -/

/-- `PG(2, 2)` (`n = 7, d = 3`), `PG(2, 4)` (`n = 21, d = 5` odd, jointly Ramanujan!), and
`PG(2, 5)` (`n = 31, d = 6`) are all strictly Ramanujan and `C_4`-free. -/
example :
    (Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (diffSetSimpleGraph singerPG22) 3 ∧
      IsBipartiteC4Free (diffSetRel singerPG22)) ∧
    (Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (diffSetSimpleGraph singerPG24) 5 ∧
      IsBipartiteC4Free (diffSetRel singerPG24) ∧
      ∀ v : ZMod 21 → ℝ,
        ∑ i : ZMod 21, (diffSetSignedMat singerPG24 *ᵥ v) i ^ 2 ≤ 16 * ∑ j : ZMod 21, v j ^ 2) ∧
    (Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (diffSetSimpleGraph singerPG25) 6 ∧
      IsBipartiteC4Free (diffSetRel singerPG25)) :=
  ⟨⟨diffSetSimpleGraph_isStrictRamanujan (by omega) singerPG22_isPlanarDifferenceSet,
      diffSetRel_c4Free singerPG22_isPlanarDifferenceSet⟩,
    ⟨diffSetSimpleGraph_isStrictRamanujan (by omega) singerPG24_isPlanarDifferenceSet,
      diffSetRel_c4Free singerPG24_isPlanarDifferenceSet,
      singerPG24_signed_ramanujan⟩,
    ⟨diffSetSimpleGraph_isStrictRamanujan (by omega) singerPG25_isPlanarDifferenceSet,
      diffSetRel_c4Free singerPG25_isPlanarDifferenceSet⟩⟩

/-! ### 3. Matched Failing Controls -/

/-- **Control 1 (`n = 8`):** fails `C_4`-freeness (girth `4`), even though both unsigned and
signed matrices are strictly Ramanujan. -/
example :
    ¬ IsBipartiteC4Free (circ014Rel 8) ∧
    Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014SimpleGraph 8) 3 ∧
    ‖signedCirc014 8‖ ≤ Real.sqrt (2179 / 275) :=
  ⟨fun hc4 => by have := (circ014_c4Free_iff (n := 8) (by omega)).1 hc4; omega,
    circ014SimpleGraph_isStrictRamanujan (by omega) (by omega),
    l2_opNorm_signedCirc014_le⟩

/-- **Control 2 (`n = 32`):** fails `IsRamanujanBipartite · 3` (unsigned spectrum crosses `2√2`),
even though `C_4`-freeness and the universal signed SOS bound `‖W^(32)‖ ≤ √(2179/275)` hold. -/
example :
    ¬ Cslib.Ramanujan.IsRamanujanBipartite (circ014SimpleGraph 32) 3 ∧
    IsBipartiteC4Free (circ014Rel 32) ∧
    ‖signedCirc014 32‖ ≤ Real.sqrt (2179 / 275) :=
  ⟨circ014SimpleGraph_not_isRamanujan_of_ge_32 (by omega),
    (circ014_c4Free_iff (n := 32) (by omega)).2 (by omega),
    l2_opNorm_signedCirc014_le⟩

/-- **Control 3 (Disconnected double cover):** `disjointDoubleGraph (circ014SimpleGraph 16)` fails
`IsRamanujanBipartite · 3`. -/
example : ¬ Cslib.Ramanujan.IsRamanujanBipartite (disjointDoubleGraph (circ014SimpleGraph 16)) 3 :=
  disjointDoubleGraph_not_isRamanujan (circ014SimpleGraph 16) (by omega)
    (circ014SimpleGraph_isRegularOfDegree (by omega))

/-- **Control 4 (Complete bipartite `K_{3, 3}`):** fails `C_4`-freeness. -/
example : ¬ IsBipartiteC4Free (fun _ _ : Fin 3 => True) :=
  completeBipartite_not_c4Free (by omega)

/-! ### 4. Standard-Axiom Guards (`propext`, `Classical.choice`, `Quot.sound` only) -/

/--
info: 'Cslib.ExplicitRamanujanMaj4.signedCirc014_opNorm_sq_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.signedCirc014_opNorm_sq_le

/--
info: 'Cslib.ExplicitRamanujanMaj4.l2_opNorm_signedCirc014_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.l2_opNorm_signedCirc014_le

/--
info: 'Cslib.ExplicitRamanujanMaj4.signedCirc014_mulVec_injective'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.signedCirc014_mulVec_injective

/--
info: 'Cslib.ExplicitRamanujanMaj4.circ014_joint_ramanujan_girth6_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.circ014_joint_ramanujan_girth6_iff

/--
info: 'Cslib.ExplicitRamanujanMaj4.circ014SimpleGraph_isStrictRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.circ014SimpleGraph_isStrictRamanujan

/--
info: 'Cslib.ExplicitRamanujanMaj4.circ014SimpleGraph_not_isRamanujan_of_ge_32'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.circ014SimpleGraph_not_isRamanujan_of_ge_32

/--
info: 'Cslib.ExplicitRamanujanMaj4.circ014BipartiteRotation_discrepancy_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.circ014BipartiteRotation_discrepancy_le

/--
info: 'Cslib.ExplicitRamanujanMaj4.bipartiteTwoLiftGraph_isStrictRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.bipartiteTwoLiftGraph_isStrictRamanujan

/--
info: 'Cslib.ExplicitRamanujanMaj4.circ014TwoLiftGraph_isStrictRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.circ014TwoLiftGraph_isStrictRamanujan

/--
info: 'Cslib.ExplicitRamanujanMaj4.diffSetSimpleGraph_isStrictRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.diffSetSimpleGraph_isStrictRamanujan

/--
info: 'Cslib.ExplicitRamanujanMaj4.singerPG24_signed_ramanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.singerPG24_signed_ramanujan

/--
info: 'Cslib.ExplicitRamanujanMaj4.pairRestrict_activeCount_ge_of_c4Free'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.pairRestrict_activeCount_ge_of_c4Free

/--
info: 'Cslib.ExplicitRamanujanMaj4.sum_sqNorm_signed_subset_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.sum_sqNorm_signed_subset_eq

/--
info: 'Cslib.ExplicitRamanujanMaj4.disjointDoubleGraph_not_isRamanujan'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.disjointDoubleGraph_not_isRamanujan

/--
info: 'Cslib.ExplicitRamanujanMaj4.explicit_ramanujan_maj4_family_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ExplicitRamanujanMaj4.explicit_ramanujan_maj4_family_witness

end CslibFrontierTests.Foundations.Combinatorics.Expander.ExplicitRamanujanMaj4
