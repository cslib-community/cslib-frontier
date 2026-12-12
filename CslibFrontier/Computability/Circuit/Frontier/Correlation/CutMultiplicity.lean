/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.Rectangle
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
import CslibFrontier.Computability.Circuit.Frontier.Correlation.RealRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EntrywisePolynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Quadratic correlation from the number of distinct cut multiplicities

Across a cut with `w` crossing wires, count how many **different assignments to the cut**
extend to a satisfying assignment on each input. Witnesses inducing the same cut assignment
count only once. Suppose the positive counts take at most `d` distinct values, with no
restriction on their magnitudes. For a quadratic form with polar rank `ρ` across the input
partition, the squared correlation with nondeterministic acceptance is at most
`(2^w + d).choose d / 2^ρ`.

Splicing gives a factorization of the count matrix through all cut assignments. Interpolating
the acceptance sign on the attained counts costs degree `d`. Applying the real-rank bound to
the resulting matrix gives an average-case obstruction even with many accepting witnesses.

## Main results

* `Network.sq_correlation_quadForm_mul_le_of_cutMultiplicity` works for Boolean networks.
* `sq_correlation_quadForm_mul_le_of_hiddenCutMultiplicity` specializes to a circuit with
  existentially quantified inputs and an arbitrary acceptance predicate on each output.

This finite criterion combines the polynomial method with the frontier compiler.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

namespace Network

variable {ι V E : Type*}

/-- Assignments to the crossing edges that extend to a satisfying edge assignment on `x`. -/
@[expose] def feasibleCutStates {U : Type*} (N : Network U ι V E) (L : Set V) (x : ι → U) :
    Set (N.edgeCut L → U) :=
  {s | ∃ α, N.Satisfies x α ∧ (N.edgeCut L).domRestrict α = s}

variable (N : Network Bool ι V E) (L : Set V)

/-- Each possible cut assignment is feasible on a rectangle, even in an ambiguous network. -/
theorem mem_feasibleCutStates_iff (s : N.edgeCut L → Bool) (z : ι → Bool) :
    s ∈ N.feasibleCutStates L z ↔
      (∃ x, (N.readIn L).domRestrict x = (N.readIn L).domRestrict z ∧
        s ∈ N.feasibleCutStates L x) ∧
      (∃ y, (N.readIn L)ᶜ.domRestrict y = (N.readIn L)ᶜ.domRestrict z ∧
        s ∈ N.feasibleCutStates L y) := by
  refine ⟨fun h => ⟨⟨z, rfl, h⟩, ⟨z, rfl, h⟩⟩, ?_⟩
  rintro ⟨⟨x, hx, α, hα, ha⟩, y, hy, β, hβ, hb⟩
  obtain ⟨γ, hγ, hγα, -⟩ := hα.splice hβ
    (domRestrict_eq_domRestrict_iff.mp (ha.trans hb.symm))
    (domRestrict_eq_domRestrict_iff.mp hx.symm) (domRestrict_eq_domRestrict_iff.mp hy.symm)
  exact ⟨γ, hγ, (domRestrict_eq_domRestrict_iff.mpr
    (hγα.mono (N.edgeCut_subset_touching L))).trans ha⟩

variable [Finite E]

open Classical in
/-- The cut multiplicity factors through one index per assignment of the crossing wires. -/
private theorem rank_cutMultiplicity [Finite ι] :
    let X := N.readIn L
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ((N.feasibleCutStates L (e.symm (p, q))).ncard : ℝ)).rank ≤ 2 ^ (N.edgeCut L).ncard := by
  let X := N.readIn L
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let A : Matrix (X → Bool) (N.edgeCut L → Bool) ℝ := Matrix.of fun p s =>
    if ∃ x, X.domRestrict x = p ∧ s ∈ N.feasibleCutStates L x then 1 else 0
  let B : Matrix (N.edgeCut L → Bool) (↥Xᶜ → Bool) ℝ := Matrix.of fun s q =>
    if ∃ y, Xᶜ.domRestrict y = q ∧ s ∈ N.feasibleCutStates L y then 1 else 0
  have h : (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ((N.feasibleCutStates L (e.symm (p, q))).ncard : ℝ)) = A * B := by
    ext p q
    let z := e.symm (p, q)
    have hp : (N.readIn L).domRestrict z = p := congrArg Prod.fst (e.apply_symm_apply (p, q))
    have hq : (N.readIn L)ᶜ.domRestrict z = q := congrArg Prod.snd (e.apply_symm_apply (p, q))
    have hc : (N.feasibleCutStates L z).toFinset =
        Finset.univ.filter fun s => s ∈ N.feasibleCutStates L z := by ext s; simp
    change ((N.feasibleCutStates L z).ncard : ℝ) = _
    rw [ncard_eq_toFinset_card', hc, ← Finset.sum_boole, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs := N.mem_feasibleCutStates_iff L s z
    rw [hp, hq] at hs
    simp only [A, B, X, Matrix.of_apply, hs, ite_mul, one_mul, zero_mul, ite_and]
  dsimp only
  rw [h]
  refine (rank_mul_le_left A B).trans ((rank_le_card_width A).trans ?_)
  simp only [Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard, le_refl]

open Polynomial in
/-- Interpolate the sign of acceptance directly to avoid a rank-one correction. -/
private theorem exists_count_sign_polynomial (D : Finset ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ D.card ∧ p.eval 0 = 1 ∧
      ∀ k ∈ D, k ≠ 0 → p.eval (k : ℝ) = -1 := by
  let g : ℕ → Polynomial ℝ := fun k => 1 - C (k : ℝ)⁻¹ * X
  refine ⟨C (2 : ℝ) * (∏ k ∈ D, g k) - 1, ?_, ?_, ?_⟩
  · have hg (k : ℕ) : (g k).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X)
    refine (natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans ?_) (by simp))
    refine (natDegree_prod_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := D) fun k _ => hg k
  · norm_num [eval_prod, g]
  · intro k hk hk₀
    have h : (∏ i ∈ D, (g i).eval (k : ℝ)) = 0 := by
      apply Finset.prod_eq_zero hk
      simp [g, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk₀ : (k : ℝ) ≠ 0)]
    rw [eval_sub, eval_mul, eval_prod, h, mul_zero, eval_one, zero_sub]

/-- **Distinct cut multiplicities.** Suppose every accepted input has a number of feasible
cut assignments belonging to `D`. Squared correlation times `2^ρ` is at most the number of
monomials of degree at most `D.card` on the space indexed by cut assignments. There is no
bound on the number of ways a fixed cut assignment can be extended. -/
theorem sq_correlation_quadForm_mul_le_of_cutMultiplicity [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (D : Finset ℕ)
    (hD : ∀ x ∈ N.accepted, (N.feasibleCutStates L x).ncard ∈ D) :
    correlation {x | BitString.quadForm Q x} N.accepted ^ 2 *
        2 ^ (Q + Qᵀ).cutRank (N.readIn L) ≤
      ((2 ^ (N.edgeCut L).ncard + D.card).choose D.card : ℕ) := by
  classical
  obtain ⟨p, hp, hzero, hpos⟩ := exists_count_sign_polynomial D
  let X := N.readIn L
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let M := Matrix.of fun (u : X → Bool) (v : ↥Xᶜ → Bool) =>
    ((N.feasibleCutStates L (e.symm (u, v))).ncard : ℝ)
  have he : Communication.signMatrix ℝ (cutFun N.accepted X) = M.map fun x => p.eval x := by
    ext u v
    let x := e.symm (u, v)
    simp only [Communication.signMatrix_apply, cutFun_eq_true_iff, Matrix.map_apply]
    change (if x ∈ N.accepted then (-1 : ℝ) else 1) =
      p.eval ((N.feasibleCutStates L x).ncard : ℝ)
    by_cases hx : x ∈ N.accepted
    · rw [ite_eq_left hx]
      obtain ⟨α, hα⟩ := hx
      have hm : (N.edgeCut L).domRestrict α ∈ N.feasibleCutStates L x := ⟨α, hα, rfl⟩
      exact (hpos _ (hD x ⟨α, hα⟩) (ncard_ne_zero_of_mem hm)).symm
    · have hempty : N.feasibleCutStates L x = ∅ := by
        ext s
        simp only [feasibleCutStates, mem_ofPred_eq, notMem_empty, iff_false]
        exact fun ⟨α, hα, _⟩ => hx ⟨α, hα⟩
      rw [ite_eq_right hx, hempty, ncard_empty, Nat.cast_zero, hzero]
  refine (sq_correlation_quadForm_mul_le_rank_signMatrix Q N.accepted X).trans ?_
  rw [he]
  exact Nat.cast_le.mpr ((M.rank_map_eval_le_choose p hp).trans
    (Nat.choose_le_choose _ (Nat.add_le_add_right (N.rank_cutMultiplicity L) _)))

end Network

/-- **Nondeterministic circuits.** Hide the witness inputs. At a vertex cut `L`, it suffices
to control the set of possible positive counts of feasible crossing-wire assignments. The
correlation is measured over the visible inputs alone. -/
theorem sq_correlation_quadForm_mul_le_of_hiddenCutMultiplicity
    {σ : Signature} {n k m : ℕ} (c : Circuit σ (n + k) m) (I : Interpretation σ Bool)
    (Acc : Fin m → Set Bool) (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (D : Finset ℕ) (hD : ∀ x, (∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o) →
      ((Compiler.hiddenNetwork c I Acc).feasibleCutStates L x).ncard ∈ D) :
    correlation {x | BitString.quadForm Q x}
        {x | ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o} ^ 2 *
        2 ^ (Q + Qᵀ).cutRank ((Compiler.hiddenNetwork c I Acc).readIn L) ≤
      ((2 ^ ((Compiler.graph c).edgeCut L).ncard + D.card).choose D.card : ℕ) := by
  rw [← Compiler.accepted_hiddenNetwork c I Acc]
  apply Network.sq_correlation_quadForm_mul_le_of_cutMultiplicity
  rw [Compiler.accepted_hiddenNetwork]
  exact hD

end Cslib.Circuits.Frontier
