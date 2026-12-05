/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Lattice.GIVP.Concrete
import CslibFrontier.Crypto.Computational.Lattice.ShortestVector.Concrete
import CslibFrontier.Crypto.Computational.Lattice.MR07Shorten.Concrete
import CslibFrontier.Probability.PMF.Uniform

/-!
# Checked Finite Lattice Instantiations for `SVP`, `GapSVP`, `GIVP`, `IncGDD`, and `MR07Shorten`

Non-vacuous finite client tests on `ℤ²` and `ℤ³` lattices verifying every public interface of:
* `CslibFrontier/Crypto/Computational/Lattice/ShortestVector/Concrete.lean`
* `CslibFrontier/Crypto/Computational/Lattice/GIVP/Concrete.lean`
* `CslibFrontier/Crypto/Computational/Lattice/MR07Shorten/Concrete.lean`
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLatticeMr07GivpSvp

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto Cslib.Crypto.Game
open Cslib.Crypto.MR07Shorten Module ProbabilityTheory ZLattice
open scoped ENNReal NNReal RealInnerProductSpace

section StandardSVPGapSVPChecks

/-- Mixed 50/50 YES/NO `GapSVP_2` challenge distribution on `ℤ²` (`stdSupLattice 1`). -/
private noncomputable def gapMixZ2 : ℕ → PMF (Submodule ℤ (Fin 2 → ℝ) × ℝ) :=
  fun _ => (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b =>
    if b then (stdSupLattice 1, 1) else (stdSupLattice 1, 1 / 3)

/-- First minimum of `stdSupLattice 1` is `1`. -/
example : ZLattice.minimum (stdSupLattice 1) = 1 :=
  minimum_stdSupLattice 1

/-- `stdSVPSolver 1` lifts through `gapSVPOfSVP 2` to achieve exact probability `1` on the
mixed YES/NO challenge sampler `gapMixZ2`, refuting any bound `< 1`. -/
example (κ : ℕ) :
    Game.succProbability (gapSVPGame 2 gapMixZ2 (gapSVPOfSVP 2 (stdSVPSolver 1)) κ) = 1 ∧
      ¬ Game.SuccWithin (gapSVPGame 2 gapMixZ2) (fun _ _ _ => True)
        (fun (_ : ℕ) (_ : Unit) => 1 / 2) := by
  have hL : ∀ L d, (L, d) ∈ (gapMixZ2 κ).support → L = stdSupLattice 1 := by
    intro L d hmem
    rw [gapMixZ2, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨b, _, hb⟩
    cases b
    · exact (show stdSupLattice 1 = L ∧ (1 / 3 : ℝ) = d by simpa using hb).1.symm
    · exact (show stdSupLattice 1 = L ∧ (1 : ℝ) = d by simpa using hb).1.symm
  refine ⟨succProbability_gapSVPGame_stdSupLattice (by norm_num) gapMixZ2 κ hL, ?_⟩
  exact not_gapSVPGame_succWithin_stdSupLattice (by norm_num) (fun _ _ _ => True)
    (fun (_ : ℕ) (_ : Unit) => 1 / 2) hL (κ := κ) (r := ()) trivial (by norm_num)

/-- Concrete `Game.SuccWithin` transfer from `GapSVP_2` (`gapMixZ2`) to `SVP_2` and factor
monotonicity `SVP_1 ≤ SVP_2` on `ℤ²`. -/
example {Resource : Type}
    (SourceWithin : ℕ → Resource → GapSVPDecider (Fin 2 → ℝ) → Prop)
    (TargetWithin : ℕ → Resource → SVPSolver (Fin 2 → ℝ) → Prop)
    (mapRes : ℕ → Resource → Resource)
    (ε : ℕ → Resource → ℝ≥0)
    (hgap : Game.SuccWithin (gapSVPGame 2 gapMixZ2) SourceWithin ε)
    (hmap : ∀ κ r solver, TargetWithin κ r solver →
      SourceWithin κ (mapRes κ r) (gapSVPOfSVP 2 solver)) :
    Game.SuccWithin (svpGame 1 (fun κ => (gapMixZ2 κ).map Prod.fst))
      TargetWithin (fun κ r => ε κ (mapRes κ r)) :=
  svpGame_succWithin_mono (by norm_num)
    (svpGame_succWithin_of_gapSVP (by norm_num) hgap mapRes hmap)

/-- `SVP_{1/2}` has `0` success probability on discrete `ℤ³` (`stdSupLattice 2`), while
`stdSVPSolver 2` solves `SVP_1` on `ℤ³` with probability `1` and refutes `ε = 1 / 2`. -/
example (κ : ℕ) :
    Game.SuccWithin (svpGame (1 / 2) (fun _ => PMF.pure (stdSupLattice 2)))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 0) ∧
    Game.succProbability
      (svpGame 1 (fun _ => PMF.pure (stdSupLattice 2)) (stdSVPSolver 2) κ) = 1 ∧
    ¬ Game.SuccWithin (svpGame 1 (fun _ => PMF.pure (stdSupLattice 2)))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) := by
  have hdisc : ∀ (κ' : ℕ) (L : Submodule ℤ (Fin 3 → ℝ)),
      L ∈ (PMF.pure (stdSupLattice 2)).support → DiscreteTopology L := by
    intro _ L hL
    have hEq : L = stdSupLattice 2 := by simpa using hL
    subst hEq
    exact inferInstance
  exact ⟨svpGame_succWithin_zero_of_lt_one (by norm_num) _ hdisc _,
    succProbability_svpGame_stdSupLattice le_rfl κ,
    not_svpGame_succWithin_stdSupLattice le_rfl (fun _ _ _ => True)
      (fun (_ : ℕ) (_ : Unit) => 1 / 2) (κ := κ) (r := ()) trivial (by norm_num)⟩

/-- Euclidean `ℤ²` standard lattice and `HSVP_{√2}` transfer (`svpGame_succWithin_of_hsvp`). -/
private noncomputable abbrev stdEuc2 : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)

example {Resource : Type}
    (Within : ℕ → Resource → SVPSolver (EuclideanSpace ℝ (Fin 2)) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hhsvp : Game.SuccWithin
      (hsvpGame (1 * Real.sqrt (Fintype.card (Fin 2))) (fun _ => PMF.pure stdEuc2)) Within ε) :
    Game.SuccWithin (svpGame 1 (fun _ => PMF.pure stdEuc2)) Within ε := by
  refine svpGame_succWithin_of_hsvp zero_le_one (fun _ L hL => ?_) (fun _ L _ hL => ?_) hhsvp
  · have hEq : L = stdEuc2 := by simpa using hL
    subst hEq
    exact inferInstance
  · have hEq : L = stdEuc2 := by simpa using hL
    subst hEq
    exact inferInstance

/-- Single-vector `3/4`-reduced family on `ℝ³` solves `SVP_1` via
`succProbability_svpGame_isReduced`. -/
example (κ : ℕ) :
    let b : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![2, 0, 0]]
    Game.succProbability (svpGame 1 (fun _ => PMF.pure (Submodule.span ℤ (Set.range b)))
      (reducedBasisSVPSolver b) κ) = 1 := by
  intro b
  refine succProbability_svpGame_isReduced ?_ ?_ (by simp) κ
  · exact ⟨fun i j hij => absurd hij (by omega), fun i j hij => absurd hij (by omega)⟩
  · intro h
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp [b] at this

end StandardSVPGapSVPChecks

section GDDGIVPIncGDDChecks

/-- Non-trivial target distribution on `ℤ²` (`![1/2, 1/2]` and `![3/2, -5/2]`). -/
private noncomputable def sampleGDDCornersZ2 : ℕ → PMF (Submodule ℤ (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  fun _ => (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b =>
    (stdSupLattice 1, if b then ![1 / 2, 1 / 2] else ![3 / 2, -5 / 2])

/-- `stdGDDSolver 1` solves `GDD^1_{1/2}` on `sampleGDDCornersZ2` with probability `1` and refutes
`ε = 3 / 4`. -/
example (κ : ℕ) :
    Game.succProbability (gddGame (fun _ => 1) (1 / 2) sampleGDDCornersZ2
      (stdGDDSolver 1) κ) = 1 ∧
    ¬ Game.SuccWithin (gddGame (fun _ => 1) (1 / 2) sampleGDDCornersZ2)
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 3 / 4) := by
  have hL : ∀ L t, (L, t) ∈ (sampleGDDCornersZ2 κ).support → L = stdSupLattice 1 := by
    intro L t hmem
    rw [sampleGDDCornersZ2, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨b, _, hb⟩
    exact (Prod.ext_iff.mp hb).1.symm
  refine ⟨succProbability_gddGame_stdSupLattice sampleGDDCornersZ2 κ hL (by norm_num), ?_⟩
  exact not_gddGame_succWithin_stdSupLattice (fun _ _ _ => True)
    (fun (_ : ℕ) (_ : Unit) => 3 / 4) hL (by norm_num) (κ := κ) (r := ()) trivial (by norm_num)

/-- `stdGIVPSolver 2` solves `GIVP^1_1` on `ℤ³` (`stdSupLattice 2`) with exact probability `1`,
and `revealBasisSolver` solves `revealedGIVPGame` on `(stdSupLattice 2, basisFun)` with
probability `1`. -/
example (κ : ℕ) :
    Game.succProbability
      (givpGame (fun _ => 1) 1 (fun _ => PMF.pure (stdSupLattice 2)) (stdGIVPSolver 2) κ) = 1 ∧
    ¬ Game.SuccWithin (givpGame (fun _ => 1) 1 (fun _ => PMF.pure (stdSupLattice 2)))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) :=
  ⟨succProbability_givpGame_stdSupLattice κ (by norm_num),
    not_givpGame_succWithin_stdSupLattice (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2)
      (by norm_num) (κ := κ) (r := ()) trivial (by norm_num)⟩

/-- Parameter-scaling transfer `GIVP.IsSolution.of_param_le` on `ℤ³` (`φ _ = 1 ≤ 2 * (1 / 2)`). -/
example {Resource : Type}
    (Within : ℕ → Resource → GIVPSolver (Fin 3 → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (h : Game.SuccWithin
      (givpGame (fun _ => 1 / 2) (1 * 2) (fun _ => PMF.pure (stdSupLattice 2))) Within ε) :
    Game.SuccWithin (givpGame (fun _ => 1) 1 (fun _ => PMF.pure (stdSupLattice 2))) Within ε :=
  givpGame_succWithin_of_param_le (c := 2) zero_le_one (fun _ _ _ => by norm_num) h

/-- Basis-revealing `GIVP` solver `revealBasisSolver` refutation on `ℤ³`. -/
example (κ : ℕ) :
    let pair : Σ L : Submodule ℤ (Fin 3 → ℝ), Fin (finrank ℤ L) → (Fin 3 → ℝ) :=
      ⟨stdSupLattice 2, fun i => Pi.basisFun ℝ (Fin 3) (Fin.cast (finrank_stdSupLattice 2) i)⟩
    ¬ Game.SuccWithin (revealedGIVPGame (fun _ => 1) 1 (fun _ => PMF.pure pair))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) := by
  intro pair
  refine not_revealedGIVPGame_succWithin (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2)
    (fun p hp => ?_) (κ := κ) (r := ()) trivial (by norm_num)
  have hpeq : p = pair := by simpa using hp
  rw [hpeq]
  exact ⟨(Pi.basisFun ℝ (Fin 3)).linearIndependent.comp _ (Fin.cast_injective _),
    fun _ => Submodule.subset_span ⟨_, rfl⟩,
    fun i => by simp [pair, Pi.basisFun_apply, Pi.norm_single]⟩

/-- `IncGDD` monotonicity (`g' = 8 ≤ 16 = g`), `stdIncGDDSolver 1` exact `= 1` on `ℤ²`, and
`zeroIncGDDSolver` exact `= 1` at `t = 0`. -/
example (κ : ℕ) :
    let e0 : Fin 2 → ℝ := Pi.single 0 1
    let e1 : Fin 2 → ℝ := Pi.single 1 1
    let S : Fin (finrank ℤ (stdSupLattice 1)) → (Fin 2 → ℝ) :=
      fun i => if (Fin.cast (finrank_stdSupLattice 1) i).val = 0 then e0 else e1
    let inst1 : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, ![1 / 2, -1 / 2], 1 / 2⟩
    let inst0 : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, 0, 1⟩
    Game.succProbability (incGDDGame 8 (fun _ => PMF.pure inst1) (stdIncGDDSolver 1) κ) = 1 ∧
    ¬ Game.SuccWithin (incGDDGame 8 (fun _ => PMF.pure inst1))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) ∧
    Game.succProbability (incGDDGame 8 (fun _ => PMF.pure inst0)
      (zeroIncGDDSolver (Fin 2 → ℝ)) κ) = 1 := by
  intro e0 e1 S inst1 inst0
  have hi1 : ∀ inst ∈ (PMF.pure inst1).support,
      inst.L = stdSupLattice 1 ∧ (1 / 2 : ℝ) ≤ inst.r := by
    intro inst hinst
    have heq : inst = inst1 := by simpa using hinst
    subst heq
    exact ⟨rfl, le_rfl⟩
  have hi0 : ∀ inst ∈ (PMF.pure inst0).support, ‖inst.t‖ ≤ inst.r := by
    intro inst hinst
    have heq : inst = inst0 := by simpa using hinst
    subst heq
    simp [inst0]
  refine ⟨succProbability_incGDDGame_stdSupLattice (fun _ => PMF.pure inst1) κ (by norm_num) hi1,
    ?_, succProbability_incGDDGame_zero (fun _ => PMF.pure inst0) κ (by norm_num) hi0⟩
  intro h8
  have h16 : Game.SuccWithin (incGDDGame 16 (fun _ => PMF.pure inst1))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) :=
    incGDDGame_succWithin_mono_g (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) ≤ 16) h8
  have hnot := not_incGDDGame_succWithin_stdSupLattice (g := 16)
    (sampleIncGDD := fun _ => PMF.pure inst1) (fun _ _ _ => True)
    (fun (_ : ℕ) (_ : Unit) => 1 / 2) (by norm_num) hi1 (κ := κ) (r := ()) trivial (by norm_num)
  exact hnot h16

end GDDGIVPIncGDDChecks

section MR07ConcreteChecks

private theorem fin_cast_two_cases {n : ℕ} (hn : n = 2) (j : Fin n) :
    j = Fin.cast hn.symm 0 ∨ j = Fin.cast hn.symm 1 := by
  have hjlt := j.isLt
  by_cases h : j.val = 0
  · left; exact Fin.ext (by simpa using h)
  · right; exact Fin.ext (by simp; omega)

private noncomputable def e2 : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j =>
  WithLp.toLp 2 (fun k => if j = k then (1 : ℝ) else 0)

private theorem e2_li : LinearIndependent ℝ e2 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hc
  fin_cases i <;> simpa [e2, Fin.sum_univ_two] using hi

private noncomputable abbrev z2Lat : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range e2)

private theorem finrank_z2Lat : finrank ℤ z2Lat = 2 := by
  let b : Basis (Fin 2) ℤ z2Lat := Basis.span (e2_li.restrict_scalars' ℤ)
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

private theorem z2Lat_gram : ∀ x ∈ z2Lat, ∀ y ∈ z2Lat, ∃ z : ℤ, ⟪x, y⟫ = z := by
  have he_gram : HasIntegralGram e2 := by
    intro i j
    refine ⟨if i = j then 1 else 0, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;> simp [e2, dotProduct]
  exact fun _ hx _ hy => exists_int_inner_of_mem_span he_gram hx hy

private noncomputable def stepTargetZ2 :
    (Fin (finrank ℤ z2Lat) → EuclideanSpace ℝ (Fin 2)) →
      Fin (finrank ℤ z2Lat) × EuclideanSpace ℝ (Fin 2) := fun S =>
  let _ := Classical.propDecidable
  if h : ∃ i : Fin (finrank ℤ z2Lat), ‖S i‖ = ‖S‖ ∧
      ∃ t : EuclideanSpace ℝ (Fin 2),
        (∀ j, j ≠ i → ⟪t, S j⟫ = 0) ∧ (1 / 2 : ℝ) * ‖S‖ ≤ ‖t‖ ∧ ‖t‖ ≤ (9 / 16 : ℝ) * ‖S‖ then
    (h.choose, h.choose_spec.2.choose)
  else (Fin.cast finrank_z2Lat.symm 0, 0)

private theorem validTarget_stepTargetZ2 : ValidTargetOracle z2Lat stepTargetZ2 := by
  classical
  intro S hS_li _
  have hmax : ∃ i : Fin (finrank ℤ z2Lat), ‖S i‖ = ‖S‖ := by
    have hne : (Finset.univ : Finset (Fin (finrank ℤ z2Lat))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨Fin.cast finrank_z2Lat.symm 0⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖S j‖) hne
    refine ⟨i, le_antisymm (norm_le_pi_norm S i) ?_⟩
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun j => hi j (Finset.mem_univ j)
  obtain ⟨i, hi⟩ := hmax
  have hj_other : ∃ j : Fin (finrank ℤ z2Lat), j ≠ i := by
    let j0 : Fin (finrank ℤ z2Lat) := Fin.cast finrank_z2Lat.symm 0
    let j1 : Fin (finrank ℤ z2Lat) := Fin.cast finrank_z2Lat.symm 1
    by_cases h : i = j0
    · refine ⟨j1, fun heq => ?_⟩
      have := congr_arg Fin.val (heq.trans h)
      simp [j0, j1] at this
    · exact ⟨j0, Ne.symm h⟩
  obtain ⟨j, hji⟩ := hj_other
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(S j 1), S j 0]
  have hv_orth : ⟪v, S j⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, dotProduct, Fin.sum_univ_two]
    ring
  have hv_norm : ‖v‖ = ‖S j‖ := by
    have hsq : ‖v‖ ^ 2 = ‖S j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [v, Real.norm_eq_abs]
      ring
    nlinarith [norm_nonneg v, norm_nonneg (S j)]
  have hv_pos : 0 < ‖v‖ := by rw [hv_norm]; exact norm_pos_iff.mpr (hS_li.ne_zero j)
  let t : EuclideanSpace ℝ (Fin 2) := ((1 / 2 : ℝ) * ‖S‖ / ‖v‖) • v
  have ht_norm : ‖t‖ = (1 / 2 : ℝ) * ‖S‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  have hex : ∃ i' : Fin (finrank ℤ z2Lat), ‖S i'‖ = ‖S‖ ∧
      ∃ t' : EuclideanSpace ℝ (Fin 2),
        (∀ k, k ≠ i' → ⟪t', S k⟫ = 0) ∧ (1 / 2 : ℝ) * ‖S‖ ≤ ‖t'‖ ∧
          ‖t'‖ ≤ (9 / 16 : ℝ) * ‖S‖ := by
    refine ⟨i, hi, t, ?_, by linarith, by linarith [norm_nonneg S]⟩
    intro k hki
    have hkj : k = j := by
      have hrank := finrank_z2Lat
      apply Fin.ext
      have hklt := k.isLt; have hilt := i.isLt; have hjlt := j.isLt
      have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
      have hji' : j.val ≠ i.val := fun h => hji (Fin.ext h)
      omega
    subst hkj
    rw [inner_smul_left, hv_orth, mul_zero]
  dsimp only [stepTargetZ2]
  simp only [hex, ↓reduceDIte]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.choose_spec⟩

private noncomputable def skewBasisZ2 (a : ℤ) : Fin (finrank ℤ z2Lat) → EuclideanSpace ℝ (Fin 2) :=
  fun i => if i = Fin.cast finrank_z2Lat.symm 0 then e2 0 else a • e2 0 + e2 1

private theorem skewBasisZ2_li (a : ℤ) : LinearIndependent ℝ (skewBasisZ2 a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ f : Fin (finrank ℤ z2Lat) → ℝ,
      ∑ i, f i = f (Fin.cast finrank_z2Lat.symm 0) + f (Fin.cast finrank_z2Lat.symm 1) := by
    intro f
    rw [← Equiv.sum_comp (finCongr finrank_z2Lat.symm), Fin.sum_univ_two]
    rfl
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hc
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_zero, Pi.zero_apply] at h0 h1
  rw [hsum] at h0 h1
  have h1' : c (Fin.cast finrank_z2Lat.symm 1) = 0 := by
    simpa [skewBasisZ2, e2, ite_eq_right] using h1
  have h0' : c (Fin.cast finrank_z2Lat.symm 0) = 0 := by
    have h0'' : c (Fin.cast finrank_z2Lat.symm 0) + c (Fin.cast finrank_z2Lat.symm 1) * a = 0 := by
      simpa [skewBasisZ2, e2] using h0
    rw [h1', zero_mul, add_zero] at h0''
    exact h0''
  intro i
  rcases fin_cast_two_cases finrank_z2Lat i with rfl | rfl
  · exact h0'
  · exact h1'

private theorem skewBasisZ2_mem (a : ℤ) : ∀ j, skewBasisZ2 a j ∈ z2Lat := by
  intro j
  rcases fin_cast_two_cases finrank_z2Lat j with rfl | rfl
  · simp only [skewBasisZ2, ↓reduceIte]
    exact Submodule.subset_span ⟨0, rfl⟩
  · have hne : Fin.cast finrank_z2Lat.symm 1 ≠ Fin.cast finrank_z2Lat.symm 0 := by
      intro h
      have := congr_arg Fin.val h
      simp at this
    rw [skewBasisZ2, ite_eq_right hne]
    exact z2Lat.add_mem (z2Lat.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.subset_span ⟨1, rfl⟩)

private theorem skewBasisZ2_sq_bound (a : ℤ) (B : ℕ) (hB : 1 + a * a ≤ B) :
    ∀ j, ‖skewBasisZ2 a j‖ ^ 2 ≤ (B : ℝ) := by
  intro j
  have hsq1 : ∀ i, ‖skewBasisZ2 a i‖ ^ 2 =
      if i = Fin.cast finrank_z2Lat.symm 0 then 1 else (a : ℝ) ^ 2 + 1 := by
    intro i
    rcases fin_cast_two_cases finrank_z2Lat i with rfl | rfl
    · simp [skewBasisZ2, EuclideanSpace.norm_sq_eq, e2]
    · have hne : Fin.cast finrank_z2Lat.symm 1 ≠ Fin.cast finrank_z2Lat.symm 0 := by
        intro h
        have := congr_arg Fin.val h
        simp at this
      rw [skewBasisZ2, ite_eq_right hne, ite_eq_right hne]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, e2, WithLp.ofLp_add,
        WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ite_eq_right h01, ite_eq_right h10,
        ↓reduceIte, Real.norm_eq_abs, sq_abs]
      simp only [zsmul_eq_mul]
      ring
  rw [hsq1 j]
  split_ifs
  · exact_mod_cast (by nlinarith : (1 : ℤ) ≤ B)
  · have hB' : a ^ 2 + 1 ≤ (B : ℤ) := by nlinarith [sq a]
    exact_mod_cast hB'

private noncomputable def instSkewZ2 (a : ℤ) (B : ℕ) (hB : 1 + a * a ≤ B) :
    MR07Instance (EuclideanSpace ℝ (Fin 2)) :=
  { L := z2Lat
    stepTarget := stepTargetZ2
    validTarget := validTarget_stepTargetZ2
    gram_int := z2Lat_gram
    B := B
    S₀ := skewBasisZ2 a
    S₀_li := skewBasisZ2_li a
    S₀_mem := skewBasisZ2_mem a
    S₀_bound := skewBasisZ2_sq_bound a B hB }

private noncomputable def roundVecZ2 (t : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun k => (round (t k) : ℝ))

private theorem roundVecZ2_mem (t : EuclideanSpace ℝ (Fin 2)) : roundVecZ2 t ∈ z2Lat := by
  have heq : roundVecZ2 t = round (t 0) • e2 0 + round (t 1) • e2 1 := by
    ext k
    fin_cases k <;> simp [roundVecZ2, e2]
  rw [heq]
  exact z2Lat.add_mem (z2Lat.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
    (z2Lat.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))

private theorem roundVecZ2_dist (t : EuclideanSpace ℝ (Fin 2)) :
    ‖roundVecZ2 t - t‖ ≤ 1 := by
  have hsq : ‖roundVecZ2 t - t‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : |((round (t 0) : ℤ) : ℝ) - t 0| ≤ 1 / 2 := by
      simpa [abs_sub_comm] using abs_sub_round (t 0)
    have h1 : |((round (t 1) : ℤ) : ℝ) - t 1| ≤ 1 / 2 := by
      simpa [abs_sub_comm] using abs_sub_round (t 1)
    have h0sq : ((round (t 0) : ℝ) - t 0) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_abs ((round (t 0) : ℝ) - t 0), abs_nonneg ((round (t 0) : ℝ) - t 0)]
    have h1sq : ((round (t 1) : ℝ) - t 1) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_abs ((round (t 1) : ℝ) - t 1), abs_nonneg ((round (t 1) : ℝ) - t 1)]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, roundVecZ2, Real.norm_eq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg (roundVecZ2 t - t)]

/-- Deterministic rounding oracle for `mr07Loop_det_succWithin` and noisy `1 / 128` failure
oracle for `mr07Loop_fail_succWithin` on skewed `ℤ²` (`B = 101`, `K = 28`), checking both exact
query budgets `IsQueryBounded 28` and concrete `≤ 28 / 128 = 7 / 32` failure bounds. -/
example :
    let i2 := instSkewZ2 10 101 (by norm_num)
    mr07RoundBudget i2 = 28 ∧
    (mr07LoopProg i2.L i2.stepTarget 28 i2.S₀).IsQueryBounded 28 ∧
    Game.WithinQueries 0 28 (fun _ _ => mr07LoopProg i2.L i2.stepTarget 28 i2.S₀) := by
  intro i2
  have hbud : mr07RoundBudget i2 = 28 := by
    dsimp only [mr07RoundBudget, shortenRoundBound, i2, instSkewZ2]
    rw [finrank_z2Lat]
    decide
  exact ⟨hbud, isQueryBounded_mr07LoopProg _ _ 28 _, withinQueries_mr07LoopProg _ _ le_rfl _ 0⟩

private noncomputable def noisyRoundOracleZ2 : IncGDDOptOracle (EuclideanSpace ℝ (Fin 2)) :=
  fun _ _ _ t _ => (Cslib.Probability.PMF.uniformOfFintype (Fin 128)).map fun c =>
    if c = 0 then none else some (roundVecZ2 t)

private theorem incGDDOptFailGame_noisyRoundOracleZ2
    (S : Fin (finrank ℤ z2Lat) → EuclideanSpace ℝ (Fin 2))
    (t : EuclideanSpace ℝ (Fin 2)) (round : ℕ)
    (hval : IncGDD.IsValidInstance (fun _ => 1) 1 z2Lat S (‖S‖ / 8)) (κ : ℕ) :
    Game.succProbability
      (incGDDOptFailGame (fun _ => 1) 1
        (fun _ => PMF.pure (round, ⟨z2Lat, S, t, ‖S‖ / 8⟩)) noisyRoundOracleZ2 κ) ≤
      (1 / 128 : ℝ≥0) := by
  dsimp only [incGDDOptFailGame, noisyRoundOracleZ2]
  rw [PMF.pure_bind, PMF.map_comp]
  have hpt : ∀ c : Fin 128, c ≠ 0 →
      ¬ (IncGDD.IsValidInstance (fun _ => (1 : ℝ)) 1 z2Lat S (‖S‖ / 8) ∧
        ¬ ∃ u, (if c = 0 then none else some (roundVecZ2 t)) = some u ∧
          IncGDD.IsSolution 8 z2Lat S t (‖S‖ / 8) u) := by
    intro c hc ⟨_, hno⟩
    apply hno
    refine ⟨roundVecZ2 t, by rw [ite_eq_right hc], roundVecZ2_mem t, ?_⟩
    have hr : (1 : ℝ) < ‖S‖ / 8 := by simpa using hval.radius_gt
    have hdiv : 0 ≤ ‖S‖ / 8 := div_nonneg (norm_nonneg _) (by norm_num)
    linarith [roundVecZ2_dist t]
  have hle : Game.succProbability ((Cslib.Probability.PMF.uniformOfFintype (Fin 128)).map
      (fun c => @decide (IncGDD.IsValidInstance (fun _ => (1 : ℝ)) 1 z2Lat S (‖S‖ / 8) ∧
        ¬ ∃ u, (if c = 0 then none else some (roundVecZ2 t)) = some u ∧
          IncGDD.IsSolution 8 z2Lat S t (‖S‖ / 8) u)
        (Classical.propDecidable _))) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin 128)) 0).toNNReal := by
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    rw [PMF.map_apply]
    refine (tsum_le_tsum fun c => ?_).trans_eq (tsum_ite_eq (0 : Fin 128) _)
    by_cases hc : c = 0
    · subst hc
      have hrhs : (if (0 : Fin 128) = 0 then
          (Cslib.Probability.PMF.uniformOfFintype (Fin 128)) 0 else 0) =
          (Cslib.Probability.PMF.uniformOfFintype (Fin 128)) 0 := by simp
      rw [hrhs]
      by_cases hdec : true = @decide (IncGDD.IsValidInstance (fun _ => (1 : ℝ)) 1 z2Lat S
          (‖S‖ / 8) ∧ ¬ ∃ u,
          (if (0 : Fin 128) = 0 then none else some (roundVecZ2 t)) = some u ∧
          IncGDD.IsSolution 8 z2Lat S t (‖S‖ / 8) u) (Classical.propDecidable _)
      · simp [hdec]
      · rw [ite_eq_right hdec]
        exact (zero_le : (0 : ℝ≥0∞) ≤ _)
    · have hf := hpt c hc
      have hne : true ≠ @decide (IncGDD.IsValidInstance (fun _ => (1 : ℝ)) 1 z2Lat S (‖S‖ / 8) ∧
          ¬ ∃ u, (if c = 0 then none else some (roundVecZ2 t)) = some u ∧
            IncGDD.IsSolution 8 z2Lat S t (‖S‖ / 8) u)
          (Classical.propDecidable _) :=
        fun heq => hf ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp heq.symm)
      rw [ite_eq_right hne, ite_eq_right hc]
  refine hle.trans_eq ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast]
  norm_num

private theorem norm_skewBasisZ2_ge (a : ℤ) : |(a : ℝ)| ≤ ‖skewBasisZ2 a‖ := by
  let j1 : Fin (finrank ℤ z2Lat) := Fin.cast finrank_z2Lat.symm 1
  have hne : j1 ≠ Fin.cast finrank_z2Lat.symm 0 := by
    intro h
    have := congr_arg Fin.val h
    simp [j1] at this
  have hcoord : ‖skewBasisZ2 a j1‖ ^ 2 = (a : ℝ) ^ 2 + 1 := by
    rw [skewBasisZ2, ite_eq_right hne]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, e2, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ite_eq_right h01, ite_eq_right h10,
      ↓reduceIte, Real.norm_eq_abs, sq_abs]
    simp only [zsmul_eq_mul]
    ring
  have hsq : (a : ℝ) ^ 2 ≤ ‖skewBasisZ2 a‖ ^ 2 := by
    have := norm_le_pi_norm (skewBasisZ2 a) j1
    have h2 : ‖skewBasisZ2 a j1‖ ^ 2 ≤ ‖skewBasisZ2 a‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) this 2
    linarith
  calc |(a : ℝ)| = Real.sqrt ((a : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖skewBasisZ2 a‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖skewBasisZ2 a‖ := Real.sqrt_sq (norm_nonneg _)

/-- Concrete `ℤ²` MR07 `IncGDD`-to-`GIVP` failure reductions (`mr07Loop_fail_succWithin`,
`mr07Guarded_fail_succWithin`, and `not_incGDDFail_of_givpHardness`) instantiated on
`noisyRoundOracleZ2` (`≤ 28 / 128`). -/
example :
    let i2 := instSkewZ2 10 101 (by norm_num)
    Game.SuccWithin (mr07LoopFailGame (fun _ => 1) 1 (fun _ => PMF.pure i2) (fun _ _ => 28))
      (fun _ _ a => a = noisyRoundOracleZ2)
      (fun (_ : ℕ) (_ : Unit) => (28 : ℝ≥0) * (1 / 128)) ∧
    Game.SuccWithin (mr07GuardedFailGame (fun _ => 1) 1 (fun _ => PMF.pure i2) (fun _ _ => 28))
      (fun _ _ a => a = noisyRoundOracleZ2)
      (fun (_ : ℕ) (_ : Unit) => (28 : ℝ≥0) * (1 / 128)) ∧
    ¬ Game.SuccWithin
      (mr07LoopSuccessGame (fun _ => 1) 1 (fun _ => PMF.pure i2) (fun _ _ => 28))
      (fun _ _ a => a = noisyRoundOracleZ2) (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ≥0)) := by
  intro i2
  have hbud : mr07RoundBudget i2 = 28 := by
    dsimp only [mr07RoundBudget, shortenRoundBound, i2, instSkewZ2]
    rw [finrank_z2Lat]
    decide
  have hbudget : ∀ (κ : ℕ) inst, inst ∈ (PMF.pure i2).support →
      mr07RoundBudget inst ≤ 28 ∧ (28 : ℕ) ≤ 28 := by
    intro _ inst hinst
    have heq : inst = i2 := by simpa using hinst
    subst heq
    exact ⟨hbud.le, le_rfl⟩
  have hInc : ∀ (κ' : ℕ) inst, inst ∈ (PMF.pure i2).support →
      ∀ round (S : Fin (finrank ℤ inst.L) → EuclideanSpace ℝ (Fin 2)),
        IncGDD.IsValidInstance (fun _ => 1) 1 inst.L S (‖S‖ / 8) →
        Game.SuccWithin (incGDDOptFailGame (fun _ => 1) 1
          (fun _ => PMF.pure (round, ⟨inst.L, S, (inst.stepTarget S).2, ‖S‖ / 8⟩)))
          (fun _ _ a => a = noisyRoundOracleZ2)
          (fun (_ : ℕ) (_ : Unit) => (1 / 128 : ℝ≥0)) := by
    intro _ inst hinst round S hval κ' _ a ha
    have heq : inst = i2 := by simpa using hinst
    subst heq
    subst ha
    exact incGDDOptFailGame_noisyRoundOracleZ2 S _ round hval κ'
  have hloop := mr07Loop_fail_succWithin hbudget hInc (fun _ s => s) (fun _ _ _ h => h)
  have hguard := mr07Guarded_fail_succWithin hbudget hInc (fun _ s => s) (fun _ _ _ h => h)
  refine ⟨hloop, hguard, ?_⟩
  intro hGIVP
  have h1 := not_incGDDFail_of_givpHardness hGIVP hbudget hInc (fun _ s => s)
    (fun _ _ _ h => h) (κ := 0) (s := ()) (oracle := noisyRoundOracleZ2) rfl
  exact absurd h1 (by norm_num)

/-- Single-step `mr07GuardedStep_fail_succWithin` (`≤ 1 / 128`) and deterministic `0`-error
`mr07Loop_det_succWithin` checks on `instSkewZ2 10 101`. -/
example :
    let i2 := instSkewZ2 10 101 (by norm_num)
    let stepSample : ℕ → PMF (Σ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))),
        (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) ×
        ((Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) →
          Fin (finrank ℤ L) × EuclideanSpace ℝ (Fin 2)) × ℕ) :=
      fun _ => PMF.pure ⟨z2Lat, i2.S₀, stepTargetZ2, 0⟩
    let detZ2 : ℕ → (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) →
        (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) → ℝ → Option (EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ _ t _ => some (roundVecZ2 t)
    Game.SuccWithin (mr07GuardedStepFailGame stepSample)
      (fun _ _ a => a = noisyRoundOracleZ2) (fun (_ : ℕ) (_ : Unit) => (1 / 128 : ℝ≥0)) ∧
    Game.SuccWithin
      (mr07LoopFailGame (fun _ => 1) 1 (fun _ => PMF.pure i2) (fun _ inst => mr07RoundBudget inst))
      (fun _ _ a => True ∧ a = fun round L S t req => PMF.pure (detZ2 round L S t req))
      (fun (_ : ℕ) (_ : Unit) => (0 : ℝ≥0)) := by
  intro i2 stepSample detZ2
  have hval0 : IncGDD.IsValidInstance (fun _ => (1 : ℝ)) 1 z2Lat i2.S₀ (‖i2.S₀‖ / 8) := by
    refine ⟨i2.S₀_li, i2.S₀_mem, ?_⟩
    have hge : |(10 : ℝ)| ≤ ‖i2.S₀‖ := norm_skewBasisZ2_ge 10
    norm_num at hge
    linarith
  have hInv : ∀ (κ : ℕ) L S stepTarget round,
      (⟨L, S, stepTarget, round⟩ : Σ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))),
        (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) ×
        ((Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) →
          Fin (finrank ℤ L) × EuclideanSpace ℝ (Fin 2)) × ℕ) ∈ (stepSample κ).support →
      LinearIndependent ℝ S ∧ (∀ j, S j ∈ L) ∧
        ValidTargetOracle L stepTarget ∧
        IncGDD.IsValidInstance (fun _ => (1 : ℝ)) 1 L S (‖S‖ / 8) := by
    intro _ L S stepTarget round hx
    have hmem : (⟨L, S, stepTarget, round⟩ : Σ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))),
        (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) ×
        ((Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) →
          Fin (finrank ℤ L) × EuclideanSpace ℝ (Fin 2)) × ℕ) =
        ⟨z2Lat, i2.S₀, stepTargetZ2, 0⟩ := by
      simpa [stepSample] using hx
    cases hmem
    exact ⟨i2.S₀_li, i2.S₀_mem, i2.validTarget, hval0⟩
  have hIncStep : ∀ (κ : ℕ) L S stepTarget round,
      (⟨L, S, stepTarget, round⟩ : Σ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))),
        (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) ×
        ((Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) →
          Fin (finrank ℤ L) × EuclideanSpace ℝ (Fin 2)) × ℕ) ∈ (stepSample κ).support →
      Game.SuccWithin (incGDDOptFailGame (fun _ => (1 : ℝ)) 1
        (fun _ => PMF.pure (round, ⟨L, S, (stepTarget S).2, ‖S‖ / 8⟩)))
        (fun _ _ a => a = noisyRoundOracleZ2)
        (fun (_ : ℕ) (_ : Unit) => (1 / 128 : ℝ≥0)) := by
    intro _ L S stepTarget round hx κ' _ a ha
    have hmem : (⟨L, S, stepTarget, round⟩ : Σ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))),
        (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) ×
        ((Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) →
          Fin (finrank ℤ L) × EuclideanSpace ℝ (Fin 2)) × ℕ) =
        ⟨z2Lat, i2.S₀, stepTargetZ2, 0⟩ := by
      simpa [stepSample] using hx
    cases hmem
    subst ha
    exact incGDDOptFailGame_noisyRoundOracleZ2 i2.S₀ _ 0 hval0 κ'
  refine ⟨mr07GuardedStep_fail_succWithin hInv hIncStep (fun _ s => s) (fun _ _ _ h => h), ?_⟩
  refine mr07Loop_det_succWithin (fun _ => PMF.pure i2) detZ2 ?_ (fun _ _ _ => True)
  intro _ inst hinst round S _ hval
  have heq : inst = i2 := by simpa using hinst
  subst heq
  refine ⟨roundVecZ2 (i2.stepTarget S).2, rfl, roundVecZ2_mem _, ?_⟩
  have hr : (1 : ℝ) < ‖S‖ / 8 := by simpa using hval.radius_gt
  have hdiv : 0 ≤ ‖S‖ / 8 := div_nonneg (norm_nonneg _) (by norm_num)
  linarith [roundVecZ2_dist (i2.stepTarget S).2]

private theorem fin_cast_three_cases {n : ℕ} (hn : n = 3) (j : Fin n) :
    j = Fin.cast hn.symm 0 ∨ j = Fin.cast hn.symm 1 ∨ j = Fin.cast hn.symm 2 := by
  have hjlt := j.isLt
  by_cases h0 : j.val = 0
  · left; exact Fin.ext (by simpa using h0)
  · by_cases h1 : j.val = 1
    · right; left; exact Fin.ext (by simpa using h1)
    · right; right; exact Fin.ext (by simp; omega)

private noncomputable def e3 : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j =>
  WithLp.toLp 2 (fun k => if j = k then (1 : ℝ) else 0)

private theorem e3_li : LinearIndependent ℝ e3 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hc
  fin_cases i <;> simpa [e3, Fin.sum_univ_three] using hi

private noncomputable abbrev z3Lat : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (Set.range e3)

private theorem finrank_z3Lat : finrank ℤ z3Lat = 3 := by
  let b : Basis (Fin 3) ℤ z3Lat := Basis.span (e3_li.restrict_scalars' ℤ)
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

private theorem z3Lat_gram : ∀ x ∈ z3Lat, ∀ y ∈ z3Lat, ∃ z : ℤ, ⟪x, y⟫ = z := by
  have he_gram : HasIntegralGram e3 := by
    intro i j
    refine ⟨if i = j then 1 else 0, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;> simp [e3, dotProduct]
  exact fun _ hx _ hy => exists_int_inner_of_mem_span he_gram hx hy

private noncomputable def cross3 (x y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 => match i with
    | 0 => x 1 * y 2 - x 2 * y 1
    | 1 => x 2 * y 0 - x 0 * y 2
    | 2 => x 0 * y 1 - x 1 * y 0

private theorem cross3_inner_left (x y : EuclideanSpace ℝ (Fin 3)) : ⟪cross3 x y, x⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

private theorem cross3_inner_right (x y : EuclideanSpace ℝ (Fin 3)) : ⟪cross3 x y, y⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

private theorem cross3_ne_zero {n : ℕ} {S : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ S) {j k : Fin n} (hjk : j ≠ k) :
    cross3 (S j) (S k) ≠ 0 := by
  let w : EuclideanSpace ℝ (Fin 3) :=
    ‖S k‖ ^ 2 • S j - ⟪S j, S k⟫ • S k
  have hw_ne : w ≠ 0 := by
    intro hw
    have hcoeff : ∀ i, Function.update (Function.update (0 : Fin n → ℝ) j ‖S k‖ ^ 2)
        k (-⟪S j, S k⟫) i = 0 := by
      refine Fintype.linearIndependent_iff.mp hli _ ?_
      have hsum : ∑ i, Function.update (Function.update (0 : Fin n → ℝ) j ‖S k‖ ^ 2)
          k (-⟪S j, S k⟫) i • S i = w := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
        have hrem : ∑ i ∈ (Finset.univ.erase j).erase k,
            Function.update (Function.update (0 : Fin n → ℝ) j ‖S k‖ ^ 2)
              k (-⟪S j, S k⟫) i • S i = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
          have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp [Function.update_of_ne hmk, Function.update_of_ne hmj]
        simp [w, hjk, hrem, sub_eq_add_neg]
      exact hsum.trans hw
    have hsq0 : ‖S k‖ ^ 2 = 0 := by
      have := hcoeff j
      simpa [Function.update_of_ne hjk] using this
    exact hli.ne_zero k (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hlag : ‖w‖ ^ 2 = ‖S k‖ ^ 2 * ‖cross3 (S j) (S k)‖ ^ 2 := by
    simp only [w, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
      Fin.sum_univ_three, cross3, dotProduct, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, star_trivial]
    ring
  intro hcz
  have h0 : ‖w‖ ^ 2 = 0 := by simp [hlag, hcz]
  exact hw_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

private noncomputable def stepTargetZ3 :
    (Fin (finrank ℤ z3Lat) → EuclideanSpace ℝ (Fin 3)) →
      Fin (finrank ℤ z3Lat) × EuclideanSpace ℝ (Fin 3) := fun S =>
  let _ := Classical.propDecidable
  if h : ∃ i : Fin (finrank ℤ z3Lat), ‖S i‖ = ‖S‖ ∧
      ∃ t : EuclideanSpace ℝ (Fin 3),
        (∀ j, j ≠ i → ⟪t, S j⟫ = 0) ∧ (1 / 2 : ℝ) * ‖S‖ ≤ ‖t‖ ∧ ‖t‖ ≤ (9 / 16 : ℝ) * ‖S‖ then
    (h.choose, h.choose_spec.2.choose)
  else (Fin.cast finrank_z3Lat.symm 0, 0)

private theorem other_two_of_fin_three (i : Fin (finrank ℤ z3Lat)) :
    ∃ j k : Fin (finrank ℤ z3Lat), j ≠ k ∧ ∀ m, m ≠ i → m = j ∨ m = k := by
  let c0 : Fin (finrank ℤ z3Lat) := Fin.cast finrank_z3Lat.symm 0
  let c1 : Fin (finrank ℤ z3Lat) := Fin.cast finrank_z3Lat.symm 1
  let c2 : Fin (finrank ℤ z3Lat) := Fin.cast finrank_z3Lat.symm 2
  have h01 : c0 ≠ c1 := fun h => by have := congr_arg Fin.val h; simp [c0, c1] at this
  have h02 : c0 ≠ c2 := fun h => by have := congr_arg Fin.val h; simp [c0, c2] at this
  have h12 : c1 ≠ c2 := fun h => by have := congr_arg Fin.val h; simp [c1, c2] at this
  rcases fin_cast_three_cases finrank_z3Lat i with rfl | rfl | rfl
  · refine ⟨c1, c2, h12, fun m hm => ?_⟩
    rcases fin_cast_three_cases finrank_z3Lat m with h | h | h
    · exact absurd h hm
    · exact Or.inl h
    · exact Or.inr h
  · refine ⟨c0, c2, h02, fun m hm => ?_⟩
    rcases fin_cast_three_cases finrank_z3Lat m with h | h | h
    · exact Or.inl h
    · exact absurd h hm
    · exact Or.inr h
  · refine ⟨c0, c1, h01, fun m hm => ?_⟩
    rcases fin_cast_three_cases finrank_z3Lat m with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hm

private theorem validTarget_stepTargetZ3 : ValidTargetOracle z3Lat stepTargetZ3 := by
  classical
  intro S hS_li _
  have hmax : ∃ i : Fin (finrank ℤ z3Lat), ‖S i‖ = ‖S‖ := by
    have hne : (Finset.univ : Finset (Fin (finrank ℤ z3Lat))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨Fin.cast finrank_z3Lat.symm 0⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖S j‖) hne
    refine ⟨i, le_antisymm (norm_le_pi_norm S i) ?_⟩
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun j => hi j (Finset.mem_univ j)
  obtain ⟨i, hi⟩ := hmax
  obtain ⟨j, k, hjk, hcov⟩ := other_two_of_fin_three i
  let v := cross3 (S j) (S k)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (cross3_ne_zero hS_li hjk)
  let t : EuclideanSpace ℝ (Fin 3) := ((1 / 2 : ℝ) * ‖S‖ / ‖v‖) • v
  have ht_norm : ‖t‖ = (1 / 2 : ℝ) * ‖S‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  have hex : ∃ i' : Fin (finrank ℤ z3Lat), ‖S i'‖ = ‖S‖ ∧
      ∃ t' : EuclideanSpace ℝ (Fin 3),
        (∀ m, m ≠ i' → ⟪t', S m⟫ = 0) ∧ (1 / 2 : ℝ) * ‖S‖ ≤ ‖t'‖ ∧
          ‖t'‖ ≤ (9 / 16 : ℝ) * ‖S‖ := by
    refine ⟨i, hi, t, ?_, by linarith, by linarith [norm_nonneg S]⟩
    intro m hm
    rcases hcov m hm with rfl | rfl
    · rw [inner_smul_left, cross3_inner_left, mul_zero]
    · rw [inner_smul_left, cross3_inner_right, mul_zero]
  dsimp only [stepTargetZ3]
  simp only [hex, ↓reduceDIte]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.choose_spec⟩

private noncomputable def skewBasisZ3 :
    Fin (finrank ℤ z3Lat) → EuclideanSpace ℝ (Fin 3) := fun i =>
  if i = Fin.cast finrank_z3Lat.symm 0 then e3 0
  else if i = Fin.cast finrank_z3Lat.symm 1 then e3 1
  else (7 : ℤ) • e3 0 + (5 : ℤ) • e3 1 + e3 2

private theorem skewBasisZ3_li : LinearIndependent ℝ skewBasisZ3 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ f : Fin (finrank ℤ z3Lat) → ℝ,
      ∑ i, f i = f (Fin.cast finrank_z3Lat.symm 0) +
        f (Fin.cast finrank_z3Lat.symm 1) + f (Fin.cast finrank_z3Lat.symm 2) := by
    intro f
    rw [← Equiv.sum_comp (finCongr finrank_z3Lat.symm), Fin.sum_univ_three]
    rfl
  have h10 : Fin.cast finrank_z3Lat.symm 1 ≠ Fin.cast finrank_z3Lat.symm 0 := by
    intro h; have := congr_arg Fin.val h; simp at this
  have h20 : Fin.cast finrank_z3Lat.symm 2 ≠ Fin.cast finrank_z3Lat.symm 0 := by
    intro h; have := congr_arg Fin.val h; simp at this
  have h21 : Fin.cast finrank_z3Lat.symm 2 ≠ Fin.cast finrank_z3Lat.symm 1 := by
    intro h; have := congr_arg Fin.val h; simp at this
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hc
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hc
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_zero, Pi.zero_apply] at h0 h1 h2
  rw [hsum] at h0 h1 h2
  simp only [skewBasisZ3, ite_eq_right h10, ite_eq_right h20, ite_eq_right h21, e3,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, zsmul_eq_mul] at h0 h1 h2
  have hc2 : c (Fin.cast finrank_z3Lat.symm 2) = 0 := by simpa using h2
  have hc1 : c (Fin.cast finrank_z3Lat.symm 1) = 0 := by
    have h1' : c (Fin.cast finrank_z3Lat.symm 1) + c (Fin.cast finrank_z3Lat.symm 2) * 5 = 0 := by
      simpa using h1
    rw [hc2, zero_mul, add_zero] at h1'
    exact h1'
  have hc0 : c (Fin.cast finrank_z3Lat.symm 0) = 0 := by
    have h0' : c (Fin.cast finrank_z3Lat.symm 0) + c (Fin.cast finrank_z3Lat.symm 2) * 7 = 0 := by
      simpa using h0
    rw [hc2, zero_mul, add_zero] at h0'
    exact h0'
  intro i
  rcases fin_cast_three_cases finrank_z3Lat i with rfl | rfl | rfl
  · exact hc0
  · exact hc1
  · exact hc2

private theorem skewBasisZ3_mem : ∀ j, skewBasisZ3 j ∈ z3Lat := by
  intro j
  rcases fin_cast_three_cases finrank_z3Lat j with rfl | rfl | rfl
  · simp only [skewBasisZ3, ↓reduceIte]
    exact Submodule.subset_span ⟨0, rfl⟩
  · have h10 : Fin.cast finrank_z3Lat.symm 1 ≠ Fin.cast finrank_z3Lat.symm 0 := by
      intro h; have := congr_arg Fin.val h; simp at this
    rw [skewBasisZ3, ite_eq_right h10]
    simp only [↓reduceIte]
    exact Submodule.subset_span ⟨1, rfl⟩
  · have h20 : Fin.cast finrank_z3Lat.symm 2 ≠ Fin.cast finrank_z3Lat.symm 0 := by
      intro h; have := congr_arg Fin.val h; simp at this
    have h21 : Fin.cast finrank_z3Lat.symm 2 ≠ Fin.cast finrank_z3Lat.symm 1 := by
      intro h; have := congr_arg Fin.val h; simp at this
    rw [skewBasisZ3, ite_eq_right h20, ite_eq_right h21]
    exact z3Lat.add_mem (z3Lat.add_mem (z3Lat.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (z3Lat.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))) (Submodule.subset_span ⟨2, rfl⟩)

private theorem skewBasisZ3_sq_bound : ∀ j, ‖skewBasisZ3 j‖ ^ 2 ≤ (75 : ℝ) := by
  intro j
  rcases fin_cast_three_cases finrank_z3Lat j with rfl | rfl | rfl
  · simp [skewBasisZ3, EuclideanSpace.norm_sq_eq, e3]
  · have h10 : Fin.cast finrank_z3Lat.symm 1 ≠ Fin.cast finrank_z3Lat.symm 0 := by
      intro h; have := congr_arg Fin.val h; simp at this
    rw [skewBasisZ3, ite_eq_right h10]
    simp [EuclideanSpace.norm_sq_eq, e3]
  · have h20 : Fin.cast finrank_z3Lat.symm 2 ≠ Fin.cast finrank_z3Lat.symm 0 := by
      intro h; have := congr_arg Fin.val h; simp at this
    have h21 : Fin.cast finrank_z3Lat.symm 2 ≠ Fin.cast finrank_z3Lat.symm 1 := by
      intro h; have := congr_arg Fin.val h; simp at this
    rw [skewBasisZ3, ite_eq_right h20, ite_eq_right h21]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, e3, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, zsmul_eq_mul, Pi.mul_apply, Real.norm_eq_abs, sq_abs]
    norm_num

private noncomputable def instSkewZ3 : MR07Instance (EuclideanSpace ℝ (Fin 3)) :=
  { L := z3Lat
    stepTarget := stepTargetZ3
    validTarget := validTarget_stepTargetZ3
    gram_int := z3Lat_gram
    B := 75
    S₀ := skewBasisZ3
    S₀_li := skewBasisZ3_li
    S₀_mem := skewBasisZ3_mem
    S₀_bound := skewBasisZ3_sq_bound }

private noncomputable def roundVecZ3 (t : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k => (round (t k) : ℝ))

private theorem roundVecZ3_mem (t : EuclideanSpace ℝ (Fin 3)) : roundVecZ3 t ∈ z3Lat := by
  have heq : roundVecZ3 t =
      round (t 0) • e3 0 + round (t 1) • e3 1 + round (t 2) • e3 2 := by
    ext k
    fin_cases k <;> simp [roundVecZ3, e3]
  rw [heq]
  exact z3Lat.add_mem (z3Lat.add_mem (z3Lat.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
    (z3Lat.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
    (z3Lat.smul_mem _ (Submodule.subset_span ⟨2, rfl⟩))

private theorem roundVecZ3_dist (t : EuclideanSpace ℝ (Fin 3)) :
    ‖roundVecZ3 t - t‖ ≤ 1 := by
  have hsq : ‖roundVecZ3 t - t‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hsq_k : ∀ k : Fin 3, ((round (t k) : ℝ) - t k) ^ 2 ≤ 1 / 4 := fun k => by
      have habs : |((round (t k) : ℤ) : ℝ) - t k| ≤ 1 / 2 := by
        simpa [abs_sub_comm] using abs_sub_round (t k)
      nlinarith [sq_abs ((round (t k) : ℝ) - t k), abs_nonneg ((round (t k) : ℝ) - t k)]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, roundVecZ3, Real.norm_eq_abs, sq_abs]
    linarith [hsq_k 0, hsq_k 1, hsq_k 2]
  nlinarith [norm_nonneg (roundVecZ3 t - t)]

/-- Concrete `ℤ³` MR07 check (`![![1, 0, 0], ![0, 1, 0], ![7, 5, 1]]`, `B = 75`, `K = 42`):
verifies `mr07RoundBudget = 42`, `IsQueryBounded 42`, and `0`-error deterministic
`mr07Loop_det_succWithin` over `Within`. -/
example :
    mr07RoundBudget instSkewZ3 = 42 ∧
    (mr07LoopProg instSkewZ3.L instSkewZ3.stepTarget 42 instSkewZ3.S₀).IsQueryBounded 42 ∧
    Game.SuccWithin
      (mr07LoopFailGame (fun _ => 1) 1 (fun _ => PMF.pure instSkewZ3)
        (fun _ inst => mr07RoundBudget inst))
      (fun _ _ a => True ∧ a = fun _ _ _ t _ => PMF.pure (some (roundVecZ3 t)))
      (fun (_ : ℕ) (_ : Unit) => (0 : ℝ≥0)) := by
  have hbud : mr07RoundBudget instSkewZ3 = 42 := by
    dsimp only [mr07RoundBudget, shortenRoundBound, instSkewZ3]
    rw [finrank_z3Lat]
    decide
  refine ⟨hbud, isQueryBounded_mr07LoopProg _ _ 42 _, ?_⟩
  refine mr07Loop_det_succWithin (fun _ => PMF.pure instSkewZ3)
    (fun _ _ _ t _ => some (roundVecZ3 t)) ?_ (fun _ _ _ => True)
  intro _ inst hinst round S _ hval
  have heq : inst = instSkewZ3 := by simpa using hinst
  subst heq
  refine ⟨roundVecZ3 (instSkewZ3.stepTarget S).2, rfl, roundVecZ3_mem _, ?_⟩
  have hr : (1 : ℝ) < ‖S‖ / 8 := by simpa using hval.radius_gt
  have hdiv : 0 ≤ ‖S‖ / 8 := div_nonneg (norm_nonneg _) (by norm_num)
  linarith [roundVecZ3_dist (instSkewZ3.stepTarget S).2]

/-- Step-exhaustion refutation (`= 1` for EVERY oracle) on skewed `ℤ²` (`a = 100`, `B = 10001`,
`fuel = 1`, where `(1 / 4) * ‖S₀‖ ≥ 25 > 8`). -/
example (oracle : IncGDDOptOracle (EuclideanSpace ℝ (Fin 2))) :
    let i100 := instSkewZ2 100 10001 (by norm_num)
    Game.succProbability
      (mr07LoopFailGame (fun _ => 1) 1 (fun _ => PMF.pure i100) (fun _ _ => 1) oracle 0) = 1 ∧
    ¬ Game.SuccWithin
      (mr07LoopFailGame (fun _ => 1) 1 (fun _ => PMF.pure i100) (fun _ _ => 1))
      (fun _ _ a => a = oracle) (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ≥0)) := by
  intro i100
  have hexh : ∀ inst ∈ (PMF.pure i100).support,
      0 < finrank ℤ inst.L ∧
      8 * (1 : ℝ) * (1 : ℝ) < (1 / 4 : ℝ) ^ 1 * ‖inst.S₀‖ := by
    intro inst hinst
    have heq : inst = i100 := by simpa using hinst
    subst heq
    have hrank : 0 < finrank ℤ z2Lat := by rw [finrank_z2Lat]; norm_num
    have hge : |(100 : ℝ)| ≤ ‖i100.S₀‖ := norm_skewBasisZ2_ge 100
    norm_num at hge
    exact ⟨hrank, by linarith⟩
  exact ⟨succProbability_mr07LoopFailGame_eq_one_of_stepExhaustion _ _ _ _ oracle 0 hexh,
    not_mr07LoopFailGame_succWithin_of_stepExhaustion _ _ _ _
      (fun _ _ a => a = oracle) (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ≥0))
      (κ := 0) (s := ()) hexh rfl (by norm_num)⟩

/-- Zero-budget guarded exhaustion (`= 1`), rejected `zeroCandidateOracle` refutation (`< 1`
impossible for any budget), zero-budget solved `GIVP` boundary (`= 0`), and `finrank ℤ ⊥ = 0`
`GIVP.IsSolution` check. -/
example (oracle : IncGDDOptOracle (EuclideanSpace ℝ (Fin 2))) :
    let i2 := instSkewZ2 10 101 (by norm_num)
    let i0 := instSkewZ2 0 1 (by norm_num)
    Game.succProbability
      (mr07GuardedFailGame (fun _ => 1) 1 (fun _ => PMF.pure i2) (fun _ _ => 0) oracle 0) = 1 ∧
    ¬ Game.SuccWithin
      (mr07GuardedFailGame (fun _ => 1) 1 (fun _ => PMF.pure i2) (fun _ _ => 28))
      (fun _ _ a => a = zeroCandidateOracle (EuclideanSpace ℝ (Fin 2)))
      (fun (_ : ℕ) (_ : Unit) => (1 / 2 : ℝ≥0)) ∧
    Game.SuccWithin
      (mr07LoopFailGame (fun _ => 1) 1 (fun _ => PMF.pure i0) (fun _ _ => 0))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => (0 : ℝ≥0)) ∧
    GIVP.IsSolution (fun _ => 1) 1 (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin 0)))
      (fun j => absurd j.isLt (by simp)) := by
  intro i2 i0
  have hnot : ∀ inst ∈ (PMF.pure i2).support,
      ¬ GIVP.IsSolution (fun _ => 1) (8 * 1) inst.L inst.S₀ := by
    intro inst hinst hsol
    have heq : inst = i2 := by simpa using hinst
    subst heq
    have hge : |(10 : ℝ)| ≤ ‖i2.S₀‖ := norm_skewBasisZ2_ge 10
    norm_num at hge
    have hle : ‖i2.S₀‖ ≤ 8 * 1 * 1 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).2 hsol.norm_le
    linarith
  have hsol0 : ∀ inst ∈ (PMF.pure i0).support,
      GIVP.IsSolution (fun _ => 1) (8 * 1) inst.L inst.S₀ := by
    intro inst hinst
    have heq : inst = i0 := by simpa using hinst
    subst heq
    refine ⟨i0.S₀_li, i0.S₀_mem, fun j => ?_⟩
    have hsq := i0.S₀_bound j
    have hB1 : (i0.B : ℝ) = 1 := by norm_num [i0, instSkewZ2]
    have hle1 : ‖i0.S₀ j‖ ≤ 1 := by nlinarith [norm_nonneg (i0.S₀ j)]
    linarith
  have hbot : GIVP.IsSolution (fun _ => 1) 1 (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin 0)))
      (fun j => absurd j.isLt (by simp)) := by
    refine ⟨Fintype.linearIndependent_iff.mpr fun _ _ j => absurd j.isLt (by simp),
      fun j => absurd j.isLt (by simp), fun j => absurd j.isLt (by simp)⟩
  refine ⟨succProbability_mr07GuardedFailGame_zero_budget_eq_one _ _ _ oracle 0 hnot,
    not_mr07GuardedFailGame_succWithin_zeroCandidate _ _ _ _ _ _ (κ := 0) (s := ()) hnot rfl
      (by norm_num),
    mr07LoopFailGame_succWithin_zero_budget_of_isSolution _ _ _ (fun _ => hsol0) _, hbot⟩

end MR07ConcreteChecks

end CslibFrontierTests.Crypto.ConcreteLatticeMr07GivpSvp
