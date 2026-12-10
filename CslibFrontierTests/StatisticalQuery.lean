/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

import CslibFrontier.MachineLearning.StatisticalQuery.Dimension
import CslibFrontier.MachineLearning.StatisticalQuery.DistributionalLowerBound
import CslibFrontier.MachineLearning.StatisticalQuery.Simulation
import CslibFrontier.MachineLearning.StatisticalQuery.VStat
import CslibFrontier.Probability.PMF.Coin

/-!
# Statistical query learning, dimension, simulation, and distributional SQ boundary tests

Boundary witnesses and separations across:
- `LowerBound` / `Simulation`: tolerance-`1/2` success vs tolerance-`1` failure,
  concrete `simulate` runs
- `Dimension`: empty (`0`), singleton (`1`), and `idNot` separating `sqDim = 1 < sqDimOneSided = 2`
- `DistributionalLowerBound` / `VStat`: off-support `⊤`/`0`, negative thresholds, `ε`-off-support
  perturbations, and non-full-support `Fin 3` witnesses for `HasStatDimAtLeast`, `HasSDA`, `sda`
-/

namespace CslibFrontierTests.StatisticalQuery

section LearnerAndSimulation

open Cslib Cslib.MachineLearning Cslib.MachineLearning.StatisticalQuery Cslib.Probability

private def constants : PACLearning.ConceptClass Unit Bool := {fun _ => false, fun _ => true}

private noncomputable def signQuery : Query Unit where
  toFun _ y := BitString.signVal y
  abs_le_one' _ y := (BitString.abs_signVal y).le

private noncomputable def signLearner : OracleComp (spec Unit) (Unit → Bool) :=
  OracleComp.query signQuery >>= fun a => pure fun _ => decide (a < 0)

-- Tolerance `1/2` learns `constants` exactly; tolerance `1` fails on `fun _ => true`.
example : Learns signLearner (PMF.pure ()) constants (1 / 2) 0 := by
  intro c hc h hh
  rw [signLearner, OracleComp.mem_supportWith_bind_iff] at hh
  obtain ⟨a, ha, hh⟩ := hh
  rw [OracleComp.supportWith_query] at ha
  rw [OracleComp.eq_of_mem_supportWith_pure hh]
  change |a - expect (PMF.pure ()) c signQuery| ≤ 1 / 2 at ha
  simp only [expect, signQuery, disagreement, Fintype.univ_unit, Finset.sum_singleton,
    PMF.pure_apply, ite_true, ENNReal.toReal_one, one_mul] at ha ⊢
  rcases hc with rfl | rfl
  · have : ¬ a < 0 := by rw [BitString.signVal_false] at ha; linarith [(abs_le.1 ha).1]
    simp [this]
  · have : a < 0 := by rw [BitString.signVal_true] at ha; linarith [(abs_le.1 ha).2]
    simp [this]

example : ¬ LearnsStateless signLearner (PMF.pure ()) constants 1 0 := by
  intro h
  have hvalid : ∀ φ, |(fun _ : Query Unit => (0 : ℝ)) φ - expect (PMF.pure ()) (fun _ => true) φ|
      ≤ 1 := by
    intro φ
    simp only [expect, Fintype.univ_unit, Finset.sum_singleton, PMF.pure_apply, ite_true,
      ENNReal.toReal_one, one_mul, zero_sub, abs_neg]
    exact φ.abs_le_one () true
  have hdis := h (fun _ => true) (Or.inr rfl) _ hvalid
  have hrun : run signLearner (fun _ => 0) = fun _ => false := by
    funext x
    rw [run, signLearner, OracleComp.interpret_id_query_bind]
    simp only [lt_self_iff_false, decide_false]
    rfl
  rw [hrun] at hdis
  simp [disagreement] at hdis
  linarith

-- Concrete `simulate` depends on labels (`true` → `true`, `false` → `false`).
example :
    simulate 1 (fun _ _ => ((), true) : Fin 1 → Fin 2 → Unit × Bool) signLearner = (fun _ => true) ∧
    simulate 1 (fun _ _ => ((), false) : Fin 1 → Fin 2 → Unit × Bool) signLearner =
      (fun _ => false) := by
  have ht : empirical signQuery (fun _ => ((), true) : Fin 2 → Unit × Bool) = -1 := by
    simp [empirical, signQuery]
  have hf : empirical signQuery (fun _ => ((), false) : Fin 2 → Unit × Bool) = 1 := by
    simp [empirical, signQuery]
  constructor
  · rw [signLearner, simulate_query_bind, ht, simulate_pure]; funext; simp
  · rw [signLearner, simulate_query_bind, hf, simulate_pure]; funext; simp

end LearnerAndSimulation

section Dimension

open Cslib Cslib.MachineLearning Cslib.MachineLearning.StatisticalQuery Cslib.Probability Finset

example (D : PMF Bool) : sqDim D (∅ : PACLearning.ConceptClass Bool Bool) = 0 := by simp

private def idNot : PACLearning.ConceptClass Bool Bool := {id, not}

private theorem id_ne_not : (id : Bool → Bool) ≠ not := fun h => by simpa using congrFun h true

private theorem corr_id_not : corr (PMF.uniformOfFintype Bool) id not = -1 := by
  simp only [corr, Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool, id,
    Bool.not_true, Bool.not_false, BitString.signVal_true, BitString.signVal_false]
  norm_num

-- Separating absolute (`1`) and one-sided (`2`) statistical query dimensions on `{id, not}`.
example :
    sqDim (PMF.uniformOfFintype Bool) idNot = 1 ∧
    sqDimOneSided (PMF.uniformOfFintype Bool) idNot = 2 := by
  classical
  constructor
  · refine le_antisymm ?_ (one_le_sqDim ⟨id, by simp [idNot]⟩)
    by_contra hlt
    push Not at hlt
    obtain ⟨F, hFC, hF, hpair⟩ := exists_finset_card_eq_sqDim (PMF.uniformOfFintype Bool) idNot
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by rw [hF]; exact hlt)
    have h := hpair ha hb hab
    have hd : (2 : ℝ) ≤ sqDim (PMF.uniformOfFintype Bool) idNot := by exact_mod_cast hlt
    have habs : |corr (PMF.uniformOfFintype Bool) a b| = 1 := by
      rcases hFC ha with rfl | rfl <;> rcases hFC hb with rfl | rfl
      · exact absurd rfl hab
      · rw [corr_id_not, abs_neg, abs_one]
      · rw [corr_comm, corr_id_not, abs_neg, abs_one]
      · exact absurd rfl hab
    dsimp only at h
    rw [habs] at h
    have : (1 : ℝ) / sqDim (PMF.uniformOfFintype Bool) idNot ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  · refine le_antisymm ((sqDimOneSided_le_ncard _ _).trans_eq (Set.ncard_pair id_ne_not)) ?_
    have hcard : ({id, not} : Finset (Bool → Bool)).card = 2 := card_pair id_ne_not
    have h := le_sqDimOneSided (D := PMF.uniformOfFintype Bool) (C := idNot) (F := {id, not})
      (by simp [idNot]) (by
        rw [hcard, coe_pair]
        refine Set.pairwise_pair.2 fun _ => ⟨?_, ?_⟩
        · rw [corr_id_not]; norm_num
        · rw [corr_comm, corr_id_not]; norm_num)
    rwa [hcard] at h

end Dimension

section Distributional

open Cslib.MachineLearning.StatisticalQuery Cslib.Probability.PMF Finset
open scoped ENNReal

-- Off-support and negative-threshold boundaries for `discNorm` and `statDim`.
example : discNorm ({PMF.pure true} : Finset (PMF Bool)) (PMF.pure false) = ⊤ := by
  rw [discNorm_eq_top_iff]
  refine ⟨PMF.pure true, mem_singleton_self _, fun hsub => ?_⟩
  have hmem : true ∈ (PMF.pure false).support := hsub (by simp)
  simp at hmem

example (κ : ℝ) : statDim ({PMF.pure true} : Set (PMF Bool)) (PMF.pure false) κ = 0 := by
  by_contra hne
  have hge : ((1 : ℕ) : ℕ∞) ≤ statDim ({PMF.pure true} : Set (PMF Bool)) (PMF.pure false) κ :=
    Order.one_le_iff_ne_zero.mpr hne
  obtain ⟨_, hd1, 𝒟₀, hsub, hne0, hbound⟩ := hasStatDimAtLeast_of_le_statDim le_rfl hge
  obtain ⟨D', hD'⟩ := hne0
  have hEq : D' = PMF.pure true := Set.mem_singleton_iff.mp (hsub hD')
  have hle := hbound 𝒟₀ Subset.rfl ⟨D', hD'⟩
    (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd1))
  have htop : discNorm 𝒟₀ (PMF.pure false) = ⊤ := by
    rw [discNorm_eq_top_iff]
    refine ⟨D', hD', fun hsupp => ?_⟩
    have hmem : true ∈ (PMF.pure false).support := hsupp (by simp [hEq])
    simp at hmem
  rw [htop] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

example : statDim ({PMF.pure false} : Set (PMF Bool)) (PMF.pure false) (-1) = 0 := by
  by_contra hne
  have hge : ((1 : ℕ) : ℕ∞) ≤ statDim ({PMF.pure false} : Set (PMF Bool)) (PMF.pure false) (-1) :=
    Order.one_le_iff_ne_zero.mpr hne
  have ⟨hκ, _⟩ := hasStatDimAtLeast_of_le_statDim le_rfl hge
  linarith

-- Off-support, `ε`-off-support perturbation, and negative-`γ` boundaries
-- for `absAvgCorr`, `HasSDA`, `sda`.
example : absAvgCorr (PMF.pure false) (fun _ : Fin 2 => PMF.pure true) univ = ⊤ ∧
    ¬ HasSDA (PMF.pure false) (fun _ : Fin 2 => PMF.pure true) 1 2 := by
  have htop : absAvgCorr (PMF.pure false) (fun _ : Fin 2 => PMF.pure true) univ = ⊤ := by
    rw [absAvgCorr_eq_top_iff]
    refine ⟨0, mem_univ _, fun hsub => ?_⟩
    have hmem : true ∈ (PMF.pure false).support := hsub (by simp)
    simp at hmem
  refine ⟨htop, fun h => ?_⟩
  have hle := ((hasSDA_iff _ _ _ _).mp h univ (by simp) univ_nonempty).2
  rw [htop] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

example (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (γ : ℝ) :
    let F : Fin 2 → PMF Bool := fun _ => coin ⟨ε, hε0.le, hε1⟩
    sda (PMF.pure false) F γ = 0 ∧ signedSda (PMF.pure false) F γ = 0 := by
  intro F
  have hsigned : signedSda (PMF.pure false) F γ = 0 := by
    by_contra hne
    have h1 : 1 ≤ signedSda (PMF.pure false) F γ := Nat.pos_of_ne_zero hne
    have hle := ((hasSignedSDA_iff _ _ _ _).mp
      (hasSignedSDA_of_le_signedSda h1) univ (by simp) univ_nonempty).2
    have htop : signedAvgCorr (PMF.pure false) F univ = ⊤ := by
      rw [signedAvgCorr_eq_top_iff]
      refine ⟨0, mem_univ _, fun hsub => ?_⟩
      have htrue : true ∈ (F 0).support := by
        rw [PMF.mem_support_iff]
        intro h0
        have : (F 0 true).toReal = 0 := by simp [h0]
        rw [show F 0 = coin ⟨ε, hε0.le, hε1⟩ from rfl, coin_apply_toReal] at this
        simp only [↓reduceIte] at this; linarith
      have hmem : true ∈ (PMF.pure false).support := hsub htrue
      simp at hmem
    rw [htop] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  exact ⟨Nat.eq_zero_of_le_zero ((sda_le_signedSda _ _ _).trans_eq hsigned), hsigned⟩

example : sda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) = 0 ∧
    signedSda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) = 0 := by
  have hsigned : signedSda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) = 0 := by
    by_contra hne
    have h1 : 1 ≤ signedSda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) :=
      Nat.pos_of_ne_zero hne
    have hγ := ((hasSignedSDA_iff _ _ _ _).mp
      (hasSignedSDA_of_le_signedSda h1) univ (by simp) univ_nonempty).1
    linarith
  exact ⟨Nat.eq_zero_of_le_zero ((sda_le_signedSda _ _ _).trans_eq hsigned), hsigned⟩

-- Non-vacuous witness without full support on `Fin 3` (`refFin3 2 = 0`).
private noncomputable def liftFin3 (p : PMF Bool) : PMF (Fin 3) :=
  p.map fun b => if b then (1 : Fin 3) else 0

private lemma liftFin3_apply_zero (p : PMF Bool) : liftFin3 p 0 = p false := by
  simp [liftFin3, PMF.map_apply, tsum_fintype]

private lemma liftFin3_apply_one (p : PMF Bool) : liftFin3 p 1 = p true := by
  simp [liftFin3, PMF.map_apply, tsum_fintype]

private lemma liftFin3_apply_two (p : PMF Bool) : liftFin3 p 2 = 0 := by
  simp [liftFin3, PMF.map_apply, tsum_fintype]

private noncomputable def refFin3 : PMF (Fin 3) :=
  liftFin3 (coin ⟨1 / 2, by norm_num, by norm_num⟩)

private noncomputable def altFin3 : Fin 2 → PMF (Fin 3)
  | 0 => liftFin3 (coin ⟨1 / 4, by norm_num, by norm_num⟩)
  | 1 => liftFin3 (coin ⟨3 / 4, by norm_num, by norm_num⟩)

private lemma refFin3_toReal :
    (refFin3 0).toReal = 1 / 2 ∧ (refFin3 1).toReal = 1 / 2 ∧ (refFin3 2).toReal = 0 := by
  simp only [refFin3, liftFin3_apply_zero, liftFin3_apply_one, liftFin3_apply_two,
    coin_apply_toReal, ENNReal.toReal_zero]
  norm_num

private lemma altFin3_zero_toReal :
    (altFin3 0 0).toReal = 3 / 4 ∧ (altFin3 0 1).toReal = 1 / 4 ∧ (altFin3 0 2).toReal = 0 := by
  simp only [altFin3, liftFin3_apply_zero, liftFin3_apply_one, liftFin3_apply_two,
    coin_apply_toReal, ENNReal.toReal_zero]
  norm_num

private lemma altFin3_one_toReal :
    (altFin3 1 0).toReal = 1 / 4 ∧ (altFin3 1 1).toReal = 3 / 4 ∧ (altFin3 1 2).toReal = 0 := by
  simp only [altFin3, liftFin3_apply_zero, liftFin3_apply_one, liftFin3_apply_two,
    coin_apply_toReal, ENNReal.toReal_zero]
  norm_num

private lemma altFin3_support (i : Fin 2) : (altFin3 i).support ⊆ refFin3.support := by
  intro x hx
  rw [PMF.mem_support_iff] at hx ⊢
  fin_cases x
  · intro h0
    have := refFin3_toReal.1; change refFin3 0 = 0 at h0
    rw [h0, ENNReal.toReal_zero] at this; norm_num at this
  · intro h0
    have := refFin3_toReal.2.1; change refFin3 1 = 0 at h0
    rw [h0, ENNReal.toReal_zero] at this; norm_num at this
  · fin_cases i <;> exact absurd (liftFin3_apply_two _) hx

private lemma abs_pmfExpect_altFin3_sub_le (i : Fin 2) (h : Fin 3 → ℝ)
    (hh : pmfL2Norm refFin3 h = 1) :
    |pmfExpect (altFin3 i) h - pmfExpect refFin3 h| ≤ 1 / 2 := by
  have hsq : pmfExpect refFin3 (fun x => h x ^ 2) = 1 := (pmfL2Norm_eq_one_iff refFin3 h).mp hh
  simp only [pmfExpect, Fin.sum_univ_three, refFin3_toReal.1, refFin3_toReal.2.1,
    refFin3_toReal.2.2, zero_mul, add_zero] at hsq ⊢
  have hdiff_bound : |h 0 - h 1| ≤ 2 := by
    have hsq_le : (h 0 - h 1) ^ 2 ≤ 4 := by
      have : (h 0 + h 1) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith
    have := Real.abs_le_sqrt hsq_le
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  match i with
  | 0 =>
    simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1, altFin3_zero_toReal.2.2,
      zero_mul, add_zero]
    have heq : (3 / 4 * h 0 + 1 / 4 * h 1) - (1 / 2 * h 0 + 1 / 2 * h 1) =
        (1 / 4) * (h 0 - h 1) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
  | 1 =>
    simp only [altFin3_one_toReal.1, altFin3_one_toReal.2.1, altFin3_one_toReal.2.2,
      zero_mul, add_zero]
    have heq : (1 / 4 * h 0 + 3 / 4 * h 1) - (1 / 2 * h 0 + 1 / 2 * h 1) =
        -(1 / 4) * (h 0 - h 1) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith

example :
    HasStatDimAtLeast ({altFin3 0, altFin3 1, PMF.pure 2} : Set (PMF (Fin 3)))
      refFin3 (1 / 2) 2 := by
  classical
  refine ⟨by norm_num, by omega, {altFin3 0, altFin3 1}, ?_, by simp, ?_⟩
  · intro D' hD'; simp only [mem_coe, mem_insert, mem_singleton] at hD'
    rcases hD' with rfl | rfl <;> simp
  · intro 𝒟' hsub hne _
    rw [discNorm_le_ofReal_iff (by norm_num)]
    intro h hh
    rw [avgAbsDiff, div_le_iff₀ (Nat.cast_pos.mpr hne.card_pos)]
    calc ∑ D' ∈ 𝒟', |pmfExpect D' h - pmfExpect refFin3 h|
        ≤ ∑ _D' ∈ 𝒟', (1 / 2 : ℝ) := Finset.sum_le_sum fun D' hD' => by
          have hmem := hsub hD'
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact abs_pmfExpect_altFin3_sub_le 0 h hh
          · exact abs_pmfExpect_altFin3_sub_le 1 h hh
      _ = (1 / 2 : ℝ) * (𝒟'.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

example : sda refFin3 altFin3 (1 / 4) = 2 := by
  refine le_antisymm (by simpa using sda_le_card refFin3 altFin3 (1 / 4)) (le_sda (by simp) ?_)
  rw [hasSDA_iff]
  intro A _ hAne
  refine ⟨by norm_num, ?_⟩
  rw [absAvgCorr_eq_ofReal (fun i _ => altFin3_support i),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)]
  have hinner (i j : Fin 2) :
      |innerD0 refFin3 (relDensity refFin3 (altFin3 i)) (relDensity refFin3 (altFin3 j))| =
        1 / 4 := by
    simp only [innerD0_apply, relDensity_apply, Fin.sum_univ_three, refFin3_toReal.1,
      refFin3_toReal.2.1, refFin3_toReal.2.2, zero_mul, add_zero]
    match i, j with
    | 0, 0 => simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1]; norm_num
    | 0, 1 =>
      simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1,
        altFin3_one_toReal.1, altFin3_one_toReal.2.1]; norm_num
    | 1, 0 =>
      simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1,
        altFin3_one_toReal.1, altFin3_one_toReal.2.1]; norm_num
    | 1, 1 => simp only [altFin3_one_toReal.1, altFin3_one_toReal.2.1]; norm_num
  have hcard : (0 : ℝ) < (A.card : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hAne.card_pos)
  rw [div_le_iff₀ hcard]
  simp_rw [hinner, sum_const, nsmul_eq_mul]
  linarith [show (A.card : ℝ) * ((A.card : ℝ) * (1 / 4 : ℝ)) = 1 / 4 * (A.card : ℝ) ^ 2 by ring]

end Distributional

end CslibFrontierTests.StatisticalQuery
