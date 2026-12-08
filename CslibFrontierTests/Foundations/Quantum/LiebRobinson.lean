/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.LiebRobinson
import Mathlib.Tactic.FinCases

/-!
# Tests for `CslibFrontier.Foundations.Quantum.LiebRobinson`

Concrete 3-site qubit spin-chain witness (`Fin 3`, path graph `0 - 1 - 2`, nearest-neighbor
Hermitian interactions) exercising `LocalInteraction`, `setEdist`, `lieb_robinson_commutator_bound`,
`lieb_robinson_commutator_bound_right`, and `bhv_local_evolution_truncation`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.LiebRobinson

open Matrix Finset SimpleGraph Cslib.Quantum Cslib.Quantum.ErrorCorrection
open scoped Matrix.Norms.L2Operator

/-- The 3-vertex path graph `0 - 1 - 2`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private local instance : DecidableRel path3.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))

private theorem path3_degree_le (v : Fin 3) : path3.degree v ≤ 2 := by
  fin_cases v <;> decide

private theorem path3_edist_0_2_ge : ((2 : ℕ) : ℕ∞) ≤ path3.edist 0 2 := by
  have hwalk : ∀ {u v : Fin 3} (p : path3.Walk u v), (v.val : ℤ) - u.val ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c hab _ ih =>
      have hab' : a.val + 1 = b.val ∨ b.val + 1 = a.val := hab
      rw [SimpleGraph.Walk.length_cons]; omega
  by_cases htop : path3.edist 0 2 = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, hp⟩ := path3.exists_walk_of_edist_ne_top htop
    have hlen := hwalk p
    rw [← hp]
    exact_mod_cast (show 2 ≤ p.length by change (2 : ℤ) - 0 ≤ p.length at hlen; omega)

/-- Single-site diagonal Pauli-Z operator on site `s` of a 3-qubit chain. -/
noncomputable def siteZ (s : Fin 3) : QuditOp 3 2 :=
  Matrix.diagonal fun x => if x s = 0 then (1 : ℂ) else -1

private theorem siteZ_isHermitian (s : Fin 3) : (siteZ s).IsHermitian := by
  rw [Matrix.IsHermitian, siteZ, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : x s = 0 <;> simp [h]

private theorem siteZ_isSupportedOn (s : Fin 3) : IsSupportedOn {s} (siteZ s) := by
  refine ⟨Matrix.diagonal fun u =>
    if u ⟨s, Finset.mem_singleton_self s⟩ = 0 then (1 : ℂ) else -1, ?_⟩
  ext x y
  simp only [siteZ, liftOp, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h1 : ∀ i, i ∉ ({s} : Finset (Fin 3)) → x i = y i
    · by_cases h2 : (fun i : ({s} : Finset (Fin 3)) => x i.val) = fun i => y i.val
      · refine absurd (funext fun i => ?_) hxy
        by_cases hi : i = s
        · subst hi
          exact congrFun h2 ⟨i, Finset.mem_singleton_self i⟩
        · exact h1 i (by simpa using hi)
      · simp only [hxy, h2, ↓reduceIte, ite_self]
    · simp only [hxy, h1, ↓reduceIte]

private theorem siteZ_norm_le (s : Fin 3) : ‖siteZ s‖ ≤ 1 := by
  have hsq : star (siteZ s) * siteZ s = 1 := by
    ext x y
    simp only [Matrix.star_eq_conjTranspose, siteZ, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      by_cases h : x s = 0 <;> simp [h]
    · simp [hxy]
  have hnorm : ‖siteZ s‖ * ‖siteZ s‖ = ‖(1 : QuditOp 3 2)‖ := by
    rw [← CStarRing.norm_star_mul_self, hsq]
  have h1 : ‖(1 : QuditOp 3 2)‖ = 1 := norm_one
  nlinarith [norm_nonneg (siteZ s)]

private theorem path3_edist_le_one {u v : Fin 3} (h : path3.Adj u v) : path3.edist u v ≤ 1 := by
  simpa using SimpleGraph.edist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)

/-- Concrete 2-bond nearest-neighbor `ZZ`-like Hermitian interaction on `path3` (`r = 1`, `J = 1`,
`N_site = 2`). -/
noncomputable def chain3Interaction : LocalInteraction path3 2 1 1 2 where
  ι := Fin 2
  fintype := inferInstance
  decEq := inferInstance
  supp := ![{0, 1}, {1, 2}]
  term := ![siteZ 0, siteZ 2]
  J_nonneg := zero_le_one
  isHermitian k := by fin_cases k <;> exact siteZ_isHermitian _
  supported k := by
    fin_cases k
    · exact isSupportedOn_mono (by decide) (siteZ_isSupportedOn 0)
    · exact isSupportedOn_mono (by decide) (siteZ_isSupportedOn 2)
  diam_le k u hu v hv := by
    fin_cases k <;> fin_cases u <;> fin_cases v <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hu hv ⊢
    all_goals first
      | (simp [SimpleGraph.edist_self]; done)
      | exact absurd hu (by decide)
      | exact absurd hv (by decide)
      | exact path3_edist_le_one (by decide)
  norm_le k := by fin_cases k <;> exact siteZ_norm_le _
  site_card_le v := by
    fin_cases v <;> exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)

/-- Concrete Lieb-Robinson commutator bound and BHV local-evolution truncation on
`chain3Interaction` between endpoints `{0}` and `{2}` at graph distance `2` and decay `μ = 1`. -/
example (t : ℝ) :
    ‖commutator (heisenbergEvol chain3Interaction.hamiltonian t (siteZ 0)) (siteZ 2)‖ ≤
      2 * ‖siteZ 0‖ * ‖siteZ 2‖ * (({(0 : Fin 3)} : Finset (Fin 3)).card : ℝ) *
        Real.exp (lrVelocity 2 1 1 2 1 * |t| - 1 * (2 : ℕ)) ∧
    ‖heisenbergEvol chain3Interaction.hamiltonian t (siteZ 0) -
        heisenbergEvol (chain3Interaction.restrict (graphBall path3 {0} 1)).hamiltonian t
          (siteZ 0)‖ ≤
      ‖siteZ 0‖ * (({(0 : Fin 3)} : Finset (Fin 3)).card : ℝ) *
        Real.exp (bhvVelocity 2 1 1 2 1 * |t| - 1 * (1 : ℕ)) := by
  have hdist : ((2 : ℕ) : ℕ∞) ≤ setEdist path3 {0} {2} := by
    rw [le_setEdist_iff]
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact path3_edist_0_2_ge
  exact ⟨lieb_robinson_commutator_bound path3_degree_le chain3Interaction
      (siteZ_isSupportedOn 0) (siteZ_isSupportedOn 2) hdist zero_le_one t,
    bhv_local_evolution_truncation path3_degree_le chain3Interaction
      (siteZ_isSupportedOn 0) 1 zero_le_one t⟩

end CslibFrontierTests.Foundations.Quantum.LiebRobinson
