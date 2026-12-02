/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ObliviousPolyEval
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
public import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Naor–Pinkas oblivious polynomial evaluation

Concrete executable `decide` checks, explicit Lagrange weight verification, end-to-end
reconstruction completeness (including a node set containing `0`), exact `PMF` sender simulation
and indistinguishability, exact `PMF` receiver curve and chaff-table privacy (with vanishing mutual
information via `AccessStructure.Shamir`), and sharp negative boundaries over `ZMod 7` and
`ZMod 11`.
-/

public section

namespace CslibFrontierTests.Crypto.ObliviousPolyEval

open Cslib.Crypto.Protocols.ObliviousPolyEval
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Distinct nonzero query coordinates `![1, 2, 4]` over `ZMod 7`. -/
@[expose] def pts7 : Fin 3 → ZMod 7 := ![1, 2, 4]

/-- Distinct query coordinates `![0, 1, 2]` over `ZMod 7` (contains `0`, valid for recovery). -/
@[expose] def pts7WithZero : Fin 3 → ZMod 7 := ![0, 1, 2]

/-- Secret table slot indices in `Fin 2` for each of the three query coordinates. -/
@[expose] def pos7 : Fin 3 → Fin 2 := ![0, 1, 0]

/-- Chaff values embedded alongside the receiver's curve points over `ZMod 7`. -/
@[expose] def chaff7 : Fin 3 → Fin 2 → ZMod 7 := ![![6, 2], ![4, 0], ![1, 5]]

/-- Sender polynomial `P₇(y) = 2 y² + 3 y + 5` over `ZMod 7` (`P₇(3) = 4`). -/
@[expose] noncomputable def senderPoly7A : Polynomial (ZMod 7) :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 5

/-- Distinct sender polynomial `P₇'(y) = y² + 2` over `ZMod 7`, agreeing with `P₇` at `3`
(`P₇'(3) = 4`, while `P₇'(0) = 2 ≠ 5 = P₇(0)`). -/
@[expose] noncomputable def senderPoly7B : Polynomial (ZMod 7) :=
  Polynomial.X ^ 2 + Polynomial.C 2

/-- Receiver hiding curve `S₇(x) = 3 + 5 x` over `ZMod 7` (`S₇(0) = 3`). -/
@[expose] noncomputable def curvePoly7 : Polynomial (ZMod 7) :=
  Shamir.Polynomial.sharingPolynomial (3 : ZMod 7) (Shamir.Polynomial.tailPolynomial 1 ![5])

/-- Sender masking polynomial `R₇(x) = x * (4 + 6 x)` over `ZMod 7` (`R₇(0) = 0`). -/
@[expose] noncomputable def maskPoly7 : Polynomial (ZMod 7) :=
  Polynomial.X * Shamir.Polynomial.tailPolynomial 2 ![4, 6]

/-- Shamir parameters over `ZMod 7` with `threshold = 1` and evaluation points `![1, 2, 4]`. -/
@[expose] def shamirParams7 : Shamir.Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point := pts7
  point_injective := by decide
  point_nonzero := by decide

/-- Shamir parameters over `ZMod 7` with `threshold = 2` (matching `dR = 2`) for testing
uniformity of `≤ dR` evaluation responses. -/
@[expose] def shamirParams7Mask : Shamir.Params (ZMod 7) (Fin 3) where
  threshold := 2
  threshold_lt_card := by decide
  point := pts7
  point_injective := by decide
  point_nonzero := by decide

/-- Distinct nonzero query coordinates `![1, 2, 3, 4, 5]` over `ZMod 11`. -/
@[expose] def pts11 : Fin 5 → ZMod 11 := ![1, 2, 3, 4, 5]

/-- Sender polynomial `P₁₁(y) = 3 y² + 4 y + 5` over `ZMod 11` (`P₁₁(2) = 3`). -/
@[expose] noncomputable def senderPoly11A : Polynomial (ZMod 11) :=
  Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 5

/-- Distinct sender polynomial `P₁₁'(y) = y + 1` over `ZMod 11`, agreeing with `P₁₁` at `2`
(`P₁₁'(2) = 3`). -/
@[expose] noncomputable def senderPoly11B : Polynomial (ZMod 11) :=
  Polynomial.X + Polynomial.C 1

/-- Computable Lagrange weight at `0` over `ZMod 7` for `pts7 = ![1, 2, 4]`. -/
@[expose] def lagrangeWeight7 (i : Fin 3) : ZMod 7 :=
  ∏ j ∈ Finset.univ.erase i, (0 - pts7 j) / (pts7 i - pts7 j)

/-- Executable `decide` checks on `embedCurve`, Lagrange weights at `0` for `pts7 = ![1, 2, 4]`
(all equal to `5 mod 7`), and exact arithmetic recovery `5 * 6 + 5 * 1 + 5 * 5 = 4 mod 7`, paired
with `Lagrange.eval_basis` equality. -/
theorem ope_executable_witnesses :
    (∀ i : Fin 3, lagrangeWeight7 i = 5) ∧
    (∑ i : Fin 3, lagrangeWeight7 i * (![6, 1, 5] : Fin 3 → ZMod 7) i) = 4 ∧
    embedCurve pos7 chaff7 ![1, 6, 2] 0 0 = 1 ∧
    embedCurve pos7 chaff7 ![1, 6, 2] 0 1 = 2 ∧
    embedCurve pos7 chaff7 ![1, 6, 2] 1 0 = 4 ∧
    embedCurve pos7 chaff7 ![1, 6, 2] 1 1 = 6 ∧
    embedCurve pos7 chaff7 ![1, 6, 2] 2 1 = 5 ∧
    (Lagrange.basis Finset.univ pts7 0).eval 0 = 5 := by
  have hwStep (i a b : Fin 3) (he : Finset.univ.erase i = {a, b}) (hab : a ≠ b)
      (hnum : (0 - pts7 a) * (0 - pts7 b) = 5 * ((pts7 i - pts7 a) * (pts7 i - pts7 b)))
      (hden : (pts7 i - pts7 a) * (pts7 i - pts7 b) ≠ 0) : lagrangeWeight7 i = 5 := by
    rw [lagrangeWeight7, he, Finset.prod_pair hab, ← mul_div_mul_comm, div_eq_iff hden]
    exact hnum
  have hw : ∀ i : Fin 3, lagrangeWeight7 i = 5 := fun i => by
    fin_cases i
    · exact hwStep 0 1 2 (by decide) (by decide) (by decide) (by decide)
    · exact hwStep 1 0 2 (by decide) (by decide) (by decide) (by decide)
    · exact hwStep 2 0 1 (by decide) (by decide) (by decide) (by decide)
  refine ⟨hw, by simp only [hw]; decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [Lagrange.eval_basis]
  exact hw 0

private theorem natDegree_quad_le {F : Type*} [CommSemiring F] [Nontrivial F] (a b c : F) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le ?_ (by simp only [Polynomial.natDegree_C, Nat.zero_le]))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le.trans
      (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add, le_rfl])
  · exact Polynomial.natDegree_mul_le.trans
      (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add, Nat.one_le_ofNat])

private theorem natDegree_senderPoly7A : senderPoly7A.natDegree ≤ 2 :=
  natDegree_quad_le 2 3 5

private theorem natDegree_senderPoly7B : senderPoly7B.natDegree ≤ 2 := by
  rw [senderPoly7B]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp only [Polynomial.natDegree_X_pow, le_rfl])
      (by simp only [Polynomial.natDegree_C, Nat.zero_le]))

private theorem natDegree_curvePoly7 : curvePoly7.natDegree ≤ 1 :=
  Shamir.Polynomial.natDegree_sharingPolynomial_le 3 (Shamir.Polynomial.tailPolynomial 1 ![5])
    (Shamir.Polynomial.tailPolynomial_degree_lt 1 ![5])

private theorem natDegree_maskPoly7 : maskPoly7.natDegree ≤ 2 := by
  have h := Shamir.Polynomial.natDegree_sharingPolynomial_le (0 : ZMod 7)
    (Shamir.Polynomial.tailPolynomial 2 ![4, 6])
    (Shamir.Polynomial.tailPolynomial_degree_lt 2 ![4, 6])
  simpa only [maskPoly7, Shamir.Polynomial.sharingPolynomial, map_zero, zero_add] using h

private theorem natDegree_senderPoly11A : senderPoly11A.natDegree ≤ 2 :=
  natDegree_quad_le 3 4 5

private theorem natDegree_senderPoly11B : senderPoly11B.natDegree ≤ 2 := by
  rw [senderPoly11B]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp only [Polynomial.natDegree_X, Nat.one_le_ofNat])
      (by simp only [Polynomial.natDegree_C, Nat.zero_le]))

/-- End-to-end reconstruction completeness over `ZMod 7` (both on nonzero `pts7 = ![1, 2, 4]` and on
`pts7WithZero = ![0, 1, 2]` containing `0`), plus `eval_maskedCurve`, `eval_maskedCurve_zero`,
`evalPoint_embedCurve_self`, `embedCurve_of_ne`, and degree bounds. -/
theorem ope_zmod7_completeness :
    (maskedCurve senderPoly7A maskPoly7 curvePoly7).natDegree ≤ 2 ∧
    (maskedCurve senderPoly7A maskPoly7 curvePoly7).degree < (3 : ℕ) ∧
    (maskedCurve senderPoly7A maskPoly7 curvePoly7).eval 0 = 4 ∧
    evalPoint senderPoly7A maskPoly7 (pts7 0)
      (embedCurve pos7 chaff7 (fun k => curvePoly7.eval (pts7 k)) 0 (pos7 0)) =
      evalPoint senderPoly7A maskPoly7 (pts7 0) (curvePoly7.eval (pts7 0)) ∧
    embedCurve pos7 chaff7 (fun k => curvePoly7.eval (pts7 k)) 0 1 = 2 ∧
    Shamir.Polynomial.reconstruct pts7
      (fun i => evalPoint senderPoly7A maskPoly7 (pts7 i) (curvePoly7.eval (pts7 i))) = 4 ∧
    Shamir.Polynomial.reconstruct pts7WithZero
      (fun i => evalPoint senderPoly7A
        (Polynomial.X * Shamir.Polynomial.tailPolynomial 2 ![4, 6]) (pts7WithZero i)
        ((Shamir.Polynomial.sharingPolynomial 3
          (Shamir.Polynomial.tailPolynomial 1 ![5])).eval (pts7WithZero i))) = 4 := by
  have hR0 : maskPoly7.eval 0 = 0 := by
    simp only [maskPoly7, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
  have hS0 : curvePoly7.eval 0 = 3 := by
    simp only [curvePoly7, Shamir.Polynomial.sharingPolynomial_eval, zero_mul, add_zero]
  have hP3 : senderPoly7A.eval 3 = 4 := by
    simp only [senderPoly7A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hemb : evalPoint senderPoly7A maskPoly7 (pts7 0)
      (embedCurve pos7 chaff7 (fun k => curvePoly7.eval (pts7 k)) 0 (pos7 0)) =
      evalPoint senderPoly7A maskPoly7 (pts7 0) (curvePoly7.eval (pts7 0)) := by
    rw [evalPoint_embedCurve_self, eval_maskedCurve]
  have hchaff : embedCurve pos7 chaff7 (fun k => curvePoly7.eval (pts7 k)) 0 1 = 2 := by
    rw [embedCurve_of_ne pos7 chaff7 _ (by decide)]
    decide
  exact ⟨natDegree_maskedCurve_le natDegree_senderPoly7A natDegree_curvePoly7 natDegree_maskPoly7
      (by decide),
    degree_maskedCurve_lt_succ natDegree_senderPoly7A natDegree_curvePoly7 natDegree_maskPoly7
      (by decide),
    (eval_maskedCurve_zero senderPoly7A maskPoly7 curvePoly7 hR0).trans (by rw [hS0, hP3]),
    hemb, hchaff,
    (reconstruct_ope_complete natDegree_senderPoly7A natDegree_curvePoly7 natDegree_maskPoly7
      (by decide) hR0 hS0 (by decide) (by decide)).trans hP3,
    (reconstruct_ope_shamir_complete ![4, 6] ![5] 3 natDegree_senderPoly7A (by decide)
      (by decide) (by decide)).trans hP3⟩

/-- Exact `PMF` sender privacy over `ZMod 7`: simulation, point-mass uniformity, polynomial and
evaluation-view indistinguishability for `senderPoly7A` vs `senderPoly7B`, and uniformity of `≤ 2`
nonzero responses. -/
theorem ope_zmod7_sender_privacy :
    senderPoly7A.eval 0 ≠ senderPoly7B.eval 0 ∧
    maskedCurveDist 2 senderPoly7A curvePoly7 = simCurveDist 2 4 ∧
    maskedCurveDist 2 senderPoly7A curvePoly7 = maskedCurveDist 2 senderPoly7B curvePoly7 ∧
    evalViewDist 2 pts7 senderPoly7A curvePoly7 = simViewDist 2 pts7 4 ∧
    evalViewDist 2 pts7 senderPoly7A curvePoly7 = evalViewDist 2 pts7 senderPoly7B curvePoly7 ∧
    evalViewDist 2 pts7 senderPoly7A curvePoly7 =
      (PMF.uniformOfFintype (Fin 2 → ZMod 7)).map (fun r i =>
        evalPoint senderPoly7A (Polynomial.X * Shamir.Polynomial.tailPolynomial 2 r) (pts7 i)
          (curvePoly7.eval (pts7 i))) ∧
    simCurveDist 2 (4 : ZMod 7) (Polynomial.C 4 + Polynomial.X ^ 2) = (7 : ℝ≥0∞)⁻¹ ^ 2 ∧
    simCurveDist 2 (4 : ZMod 7) (Polynomial.C 5) = 0 ∧
    simCurveDist 2 (4 : ZMod 7) (Polynomial.C 4 + Polynomial.X ^ 3) = 0 ∧
    evalViewDist 2 (fun i : ({0, 1} : Finset (Fin 3)) => shamirParams7Mask.point i.val)
      senderPoly7A curvePoly7 = PMF.uniformOfFintype (({0, 1} : Finset (Fin 3)) → ZMod 7) := by
  have hS0 : curvePoly7.eval 0 = 3 := by
    simp only [curvePoly7, Shamir.Polynomial.sharingPolynomial_eval, zero_mul, add_zero]
  have hA3 : senderPoly7A.eval (curvePoly7.eval 0) = 4 := by
    rw [hS0]
    simp only [senderPoly7A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hB3 : senderPoly7B.eval (curvePoly7.eval 0) = 4 := by
    rw [hS0]
    simp only [senderPoly7B, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    decide
  have hne0 : senderPoly7A.eval 0 ≠ senderPoly7B.eval 0 := by
    simp only [senderPoly7A, senderPoly7B, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hcA : (senderPoly7A.comp curvePoly7).degree < (3 : ℕ) := by
    simpa only [maskedCurve, zero_add] using
      degree_maskedCurve_lt_succ (R := (0 : Polynomial (ZMod 7))) natDegree_senderPoly7A
        natDegree_curvePoly7 (by simp only [Polynomial.natDegree_zero, Nat.zero_le]) (by decide)
  have hmemDeg :
      (Polynomial.C (4 : ZMod 7) + Polynomial.X ^ 2).degree < ((3 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Polynomial.degree_C_le.trans_lt (by decide))
        (by simp only [Polynomial.degree_X_pow]; decide))
  have hmem0 : (Polynomial.C (4 : ZMod 7) + Polynomial.X ^ 2).eval 0 = 4 := by
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hbad0 : ¬ ((Polynomial.C (5 : ZMod 7)).degree < (3 : ℕ) ∧
      (Polynomial.C (5 : ZMod 7)).eval 0 = 4) := fun h => by
    simp only [Polynomial.eval_C] at h
    exact absurd h.right (by decide)
  have hbadDeg : ¬ ((Polynomial.C (4 : ZMod 7) + Polynomial.X ^ 3).degree < ((3 : ℕ) : WithBot ℕ) ∧
      (Polynomial.C (4 : ZMod 7) + Polynomial.X ^ 3).eval 0 = 4) := fun h => by
    have hdeg3 : (Polynomial.C (4 : ZMod 7) + Polynomial.X ^ 3).degree = ((3 : ℕ) : WithBot ℕ) := by
      rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt]
      · simp only [Polynomial.degree_X_pow]
      · exact Polynomial.degree_C_le.trans_lt (by simp only [Polynomial.degree_X_pow]; decide)
    exact absurd (hdeg3 ▸ h.left) (by decide)
  exact ⟨hne0,
    (maskedCurveDist_eq_simCurveDist hcA).trans (by rw [hA3]),
    maskedCurveDist_eq_of_eval_eq natDegree_senderPoly7A natDegree_senderPoly7B natDegree_curvePoly7
      (by decide) (hA3.trans hB3.symm),
    (evalViewDist_eq_simViewDist pts7 natDegree_senderPoly7A natDegree_curvePoly7 (by decide)).trans
      (by rw [hA3]),
    evalViewDist_eq_of_eval_eq pts7 natDegree_senderPoly7A natDegree_senderPoly7B
      natDegree_curvePoly7 (by decide) (hA3.trans hB3.symm),
    evalViewDist_eq_map_evalPoint 2 pts7 senderPoly7A curvePoly7,
    by simpa only [ZMod.card, Nat.cast_ofNat] using simCurveDist_apply_of_mem hmemDeg hmem0,
    simCurveDist_apply_of_not_mem hbad0,
    simCurveDist_apply_of_not_mem hbadDeg,
    evalViewDist_eq_uniform_of_le shamirParams7Mask {0, 1} (by decide) hcA⟩

/-- Exact `PMF` receiver privacy over `ZMod 7`: curve marginal uniformity, chaff-table
independence, and vanishing Shannon mutual information via `shamirUniform_mutualInfo_eq_zero`. -/
theorem ope_zmod7_receiver_privacy :
    (PMF.uniformOfFintype (Shamir.Randomness shamirParams7)).map
      (fun s (i : ({0} : Finset (Fin 3))) =>
        (Shamir.Polynomial.sharingPolynomial 3
          (Shamir.Polynomial.tailPolynomial 1 s)).eval (shamirParams7.point i.val)) =
      PMF.uniformOfFintype (({0} : Finset (Fin 3)) → ZMod 7) ∧
    (PMF.uniformOfFintype (Shamir.Randomness shamirParams7)).map
      (fun s (i : ({0} : Finset (Fin 3))) (j : Fin 2) =>
        embedCurve pos7 chaff7 (Shamir.share shamirParams7 s 3) i.val j) =
    (PMF.uniformOfFintype (Shamir.Randomness shamirParams7)).map
      (fun s (i : ({0} : Finset (Fin 3))) (j : Fin 2) =>
        embedCurve pos7 chaff7 (Shamir.share shamirParams7 s 5) i.val j) ∧
    PMF.mutualInfo (jointSecretView (PMF.uniformOfFintype (Shamir.Randomness shamirParams7))
      (shamirUniformAccessScheme shamirParams7).share ({0} : Finset (Fin 3))
      (PMF.uniformOfFintype (ZMod 7))) = 0 := by
  have hunauth : ¬ (shamirUniformAccessScheme shamirParams7).access.authorized
      ({0} : Finset (Fin 3)) := by
    change ¬ 2 ≤ ({0} : Finset (Fin 3)).card
    decide
  exact ⟨receiverCurveView_eq_uniform shamirParams7 {0} (by decide) 3,
    receiverTableView_eq_of_le shamirParams7 pos7 chaff7 {0} (by decide) 3 5,
    shamirUniform_mutualInfo_eq_zero shamirParams7 hunauth (PMF.uniformOfFintype (ZMod 7))⟩

/-- `ZMod 11` degree-`(2, 2)` recovery and privacy (`dR = 4`, `5` points) together with
single-point leakage at `x = 0` with `k = 2`. -/
theorem ope_zmod11_degree_two_two :
    Shamir.Polynomial.reconstruct pts11
      (fun i => evalPoint senderPoly11A
        (Polynomial.X * Shamir.Polynomial.tailPolynomial 4 ![1, 2, 3, 4]) (pts11 i)
        ((Shamir.Polynomial.sharingPolynomial 2
          (Shamir.Polynomial.tailPolynomial 2 ![5, 6])).eval (pts11 i))) = 3 ∧
    evalViewDist 4 pts11 senderPoly11A
      (Shamir.Polynomial.sharingPolynomial 2 (Shamir.Polynomial.tailPolynomial 2 ![5, 6])) =
    evalViewDist 4 pts11 senderPoly11B
      (Shamir.Polynomial.sharingPolynomial 2 (Shamir.Polynomial.tailPolynomial 2 ![5, 6])) ∧
    (PMF.uniformOfFintype (Fin 2 → ZMod 11)).map
      (fun s => (Shamir.Polynomial.sharingPolynomial 2
        (Shamir.Polynomial.tailPolynomial 2 s)).eval 0) ≠
    (PMF.uniformOfFintype (Fin 2 → ZMod 11)).map
      (fun s => (Shamir.Polynomial.sharingPolynomial 5
        (Shamir.Polynomial.tailPolynomial 2 s)).eval 0) := by
  have hP11A : senderPoly11A.eval 2 = 3 := by
    simp only [senderPoly11A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hP11B : senderPoly11B.eval 2 = 3 := by
    simp only [senderPoly11B, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    decide
  have hS11deg : (Shamir.Polynomial.sharingPolynomial (2 : ZMod 11)
      (Shamir.Polynomial.tailPolynomial 2 ![5, 6])).natDegree ≤ 2 :=
    Shamir.Polynomial.natDegree_sharingPolynomial_le 2 _
      (Shamir.Polynomial.tailPolynomial_degree_lt 2 ![5, 6])
  have hS11zero : (Shamir.Polynomial.sharingPolynomial (2 : ZMod 11)
      (Shamir.Polynomial.tailPolynomial 2 ![5, 6])).eval 0 = 2 := by
    simp only [Shamir.Polynomial.sharingPolynomial_eval, zero_mul, add_zero]
  exact ⟨(reconstruct_ope_shamir_complete ![1, 2, 3, 4] ![5, 6] 2 natDegree_senderPoly11A
      (by decide) (by decide) (by decide)).trans hP11A,
    evalViewDist_eq_of_eval_eq pts11 natDegree_senderPoly11A natDegree_senderPoly11B hS11deg
      (by decide) (by rw [hS11zero, hP11A, hP11B]),
    eval_zero_dist_ne_of_ne 2 (by decide)⟩

private theorem curvePoly7_eq : curvePoly7 = Polynomial.C 3 + Polynomial.C 5 * Polynomial.X := by
  rw [curvePoly7, Shamir.Polynomial.sharingPolynomial]
  have ht : Shamir.Polynomial.tailPolynomial 1 (![5] : Fin 1 → ZMod 7) = Polynomial.C 5 := by
    ext n
    cases n with
    | zero =>
      simpa only [Polynomial.coeff_C_zero, Fin.val_zero, Matrix.cons_val_zero] using
        Shamir.Polynomial.tailPolynomial_coeff 1 (![5] : Fin 1 → ZMod 7) 0
    | succ n =>
      rw [Polynomial.coeff_C_succ]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        ((Shamir.Polynomial.tailPolynomial_degree_lt 1 (![5] : Fin 1 → ZMod 7)).trans_le
          (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)))
  rw [ht, mul_comm]

/-- Sharp negative boundaries over `ZMod 7`: insufficient mask degree (`dR = 0` and `dR = 1 < 2`)
distinguishing both `maskedCurveDist` and `evalViewDist`, and nonzero mask constant term shifting
reconstruction from `4` to `6`. -/
theorem ope_zmod7_negative_boundaries :
    maskedCurveDist 0 senderPoly7A curvePoly7 ≠ maskedCurveDist 0 senderPoly7B curvePoly7 ∧
    maskedCurveDist 1 senderPoly7A curvePoly7 ≠ maskedCurveDist 1 senderPoly7B curvePoly7 ∧
    evalViewDist 1 pts7 senderPoly7A curvePoly7 ≠ evalViewDist 1 pts7 senderPoly7B curvePoly7 ∧
    Shamir.Polynomial.reconstruct pts7
      (fun i => evalPoint senderPoly7A (Polynomial.C 2 + maskPoly7) (pts7 i)
        (curvePoly7.eval (pts7 i))) = 6 ∧
    Shamir.Polynomial.reconstruct pts7
      (fun i => evalPoint senderPoly7A (Polynomial.C 2 + maskPoly7) (pts7 i)
        (curvePoly7.eval (pts7 i))) ≠ senderPoly7A.eval (curvePoly7.eval 0) := by
  have hcoeff2 :
      (senderPoly7A.comp curvePoly7).coeff 2 ≠ (senderPoly7B.comp curvePoly7).coeff 2 := by
    rw [curvePoly7_eq, senderPoly7A, senderPoly7B]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, sq,
      add_mul, mul_add, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_add,
      Polynomial.coeff_mul_C, Polynomial.coeff_mul_X, Polynomial.coeff_C]
    decide
  have hdegA : (senderPoly7A.comp curvePoly7).degree < Fintype.card (Fin 3) := by
    simpa only [maskedCurve, zero_add, Fintype.card_fin] using
      degree_maskedCurve_lt_succ (R := (0 : Polynomial (ZMod 7))) natDegree_senderPoly7A
        natDegree_curvePoly7 (by simp only [Polynomial.natDegree_zero, Nat.zero_le]) (by decide)
  have hdegB : (senderPoly7B.comp curvePoly7).degree < Fintype.card (Fin 3) := by
    simpa only [maskedCurve, zero_add, Fintype.card_fin] using
      degree_maskedCurve_lt_succ (R := (0 : Polynomial (ZMod 7))) natDegree_senderPoly7B
        natDegree_curvePoly7 (by simp only [Polynomial.natDegree_zero, Nat.zero_le]) (by decide)
  have hbadRdeg : (Polynomial.C (2 : ZMod 7) + maskPoly7).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp only [Polynomial.natDegree_C, Nat.zero_le]) natDegree_maskPoly7)
  have hbadMdeg : (maskedCurve senderPoly7A (Polynomial.C 2 + maskPoly7) curvePoly7).degree <
      Fintype.card (Fin 3) := by
    simpa only [Fintype.card_fin] using
      degree_maskedCurve_lt_succ natDegree_senderPoly7A natDegree_curvePoly7 hbadRdeg (by decide)
  have hbadR0 : (Polynomial.C (2 : ZMod 7) + maskPoly7).eval 0 = 2 := by
    simp only [maskPoly7, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, zero_mul, add_zero]
  have hA3 : senderPoly7A.eval (curvePoly7.eval 0) = 4 := by
    simp only [curvePoly7, Shamir.Polynomial.sharingPolynomial_eval, zero_mul, add_zero,
      senderPoly7A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    decide
  exact ⟨maskedCurveDist_ne_of_coeff_ne (by decide) hcoeff2,
    maskedCurveDist_ne_of_coeff_ne (by decide) hcoeff2,
    evalViewDist_ne_of_coeff_ne (by decide) hdegA hdegB (by decide) (by decide) hcoeff2,
    (reconstruct_evalPoint_eq (by decide) hbadMdeg).trans (by rw [hbadR0, hA3]; decide),
    reconstruct_evalPoint_ne_of_mask_zero_ne (by decide) hbadMdeg (by rw [hbadR0]; decide)⟩

end CslibFrontierTests.Crypto.ObliviousPolyEval
