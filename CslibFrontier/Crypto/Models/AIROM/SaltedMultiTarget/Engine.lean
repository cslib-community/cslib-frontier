/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Internal `BF-ROM` Engine for Salted Multi-Target Preimage and OWF Inversion

Internal proof machinery privately imported by
`CslibFrontier.Crypto.Models.AIROM.SaltedMultiTarget`.

Public interface (`Cslib.Crypto.AIROM.SaltedMultiTarget.Internal`):
* `hitTargetVecProg`, `hitTargetVec_unfixed_le`: unfixed-salt target-hitting bound
  `m * (T + 1) / |R|` (proved via private cylinder target-set induction).
* `avg_over_salts_le`, `sum_mul_scalar_sum_comm`: salt-averaging and sum-swapping lemmas.
* `hitInputProg`, `hitInputProg_avg_le`, `hitTargetVec_splice_bound`: input-hitting monitor
  and cyclic slice-shift averaging (proved via private oracle splicing, slice-permutation
  invariance, and `ZMod (Fintype.card X)` cyclic shift averaging).
-/

namespace Cslib.Crypto.AIROM.SaltedMultiTarget.Internal

open Cslib.Crypto.AIROM Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

variable {K X R : Type} [Fintype K] [DecidableEq K]
variable [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]

/-- Execute a multi-target solver `p` and verify its output `(i, x)` against `H (a, x) = y i`. -/
@[expose] public noncomputable def hitTargetVecProg {m : ℕ} (a : K) (y : Fin m → R)
    (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let ix ← p
  let r ← ProbOracleComp.query (a, ix.2)
  return decide (r = y ix.1)

omit [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R]
  [Nonempty R] in
private theorem hitTargetVecProg_bind {m : ℕ} {α : Type} (a : K) (y : Fin m → R)
    (p : ProbOracleComp (fun _ : K × X => R) α)
    (cont : α → ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    hitTargetVecProg a y (p >>= cont) = p >>= fun v => hitTargetVecProg a y (cont v) := by
  simp [hitTargetVecProg, bind_assoc]

/-- Average of `c + 1` real values bounded by `B` is at most `B`. -/
private theorem inv_mul_sum_fin_le (c : ℕ) (f : Fin (c + 1) → ℝ) {B : ℝ} (h : ∀ i, f i ≤ B) :
    ((c + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (c + 1), f i ≤ B :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]

/-- Swap a weighted outer sum with a scaled inner sum. -/
public theorem sum_mul_scalar_sum_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (c : ℝ) (f : ι → κ → ℝ) :
    (∑ i : ι, w i * (c * ∑ j : κ, f i j)) = c * ∑ j : κ, ∑ i : ι, w i * f i j := by
  calc _ = ∑ i : ι, ∑ j : κ, c * (w i * f i j) := Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : κ, ∑ i : ι, c * (w i * f i j) := Finset.sum_comm
    _ = c * ∑ j : κ, ∑ i : ι, w i * f i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- Base case of `cylinderAcc_hitTargetVec_le` for a pure output `ix`. -/
private theorem cylinderAcc_hitTargetVec_pure_le {P m : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed) (y : Fin m → R) (ix : Fin m × X) (n : ℕ)
    (J : Finset (K × X)) (hJI : Disjoint J O.fixed) (z : K × X → R)
    (hyJ : ∀ x : X, (a, x) ∈ J → z (a, x) ∉ Finset.univ.image y) :
    cylinderAcc O.toPMF J z (hitTargetVecProg a y (pure ix)) ≤
      (((Finset.univ.image y).card * (n + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) *
        (1 / (Fintype.card R : ℝ) ^ J.card) := by
  set Y : Finset R := Finset.univ.image y
  rw [show hitTargetVecProg a y (pure ix) =
      OracleComp.query (Sum.inr (a, ix.2)) >>= fun r => pure (decide (r = y ix.1)) by
    simp [hitTargetVecProg, ProbOracleComp.query]]
  have hmemY : y ix.1 ∈ Y := Finset.mem_image.mpr ⟨ix.1, Finset.mem_univ _, rfl⟩
  by_cases hxJ : (a, ix.2) ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hxJ,
      decide_eq_false (fun (hEq : z (a, ix.2) = y ix.1) => hyJ ix.2 hxJ (hEq ▸ hmemY)),
      cylinderAcc_pure_false]
    positivity
  · rw [cylinderAcc_split_coord O.toPMF z hxJ, Finset.sum_eq_single (y ix.1)]
    · have hJI' : Disjoint (insert (a, ix.2) J) O.fixed :=
        Finset.disjoint_insert_left.mpr ⟨ha ix.2, hJI⟩
      rw [decide_eq_true rfl, cylinderAcc_pure_true, O.toPMF_cylinder_toReal hJI',
        Finset.card_insert_of_notMem hxJ, pow_succ,
        show 1 / ((Fintype.card R : ℝ) ^ J.card * (Fintype.card R : ℝ)) =
          (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) by ring]
      have h1le : (1 : ℝ) ≤ ((Y.card * (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Finset.card_pos.mpr ⟨y ix.1, hmemY⟩) (Nat.succ_pos n)
      gcongr
    · exact fun r _ hne => by rw [decide_eq_false hne, cylinderAcc_pure_false]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- On-salt fresh-query step of `cylinderAcc_hitTargetVec_le`. -/
private theorem cylinderAcc_hitTargetVec_fresh_eq {P m n : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} (y : Fin m → R) {J : Finset (K × X)} (hJI : Disjoint J O.fixed) (z : K × X → R)
    (hyJ : ∀ x : X, (a, x) ∈ J → z (a, x) ∉ Finset.univ.image y) {q : K × X} (hqI : q ∉ O.fixed)
    (hqJ : q ∉ J)
    (cont : probOracleSpec (fun _ : K × X => R) (Sum.inr q) →
      ProbOracleComp (fun _ : K × X => R) (Fin m × X))
    (ih : ∀ r J', Disjoint J' O.fixed → ∀ z',
      (∀ x : X, (a, x) ∈ J' → z' (a, x) ∉ Finset.univ.image y) →
      cylinderAcc O.toPMF J' z' (hitTargetVecProg a y (cont r)) ≤
        (((Finset.univ.image y).card * (n + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) *
          (1 / (Fintype.card R : ℝ) ^ J'.card)) :
    ∑ r : R, cylinderAcc O.toPMF (insert q J) (Function.update z q r)
        (hitTargetVecProg a y (cont r)) ≤
      (((Finset.univ.image y).card * (n + 1 + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) *
        (1 / (Fintype.card R : ℝ) ^ J.card) := by
  set Y : Finset R := Finset.univ.image y
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hcard' : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
  set B : ℝ := (((Y.card * (n + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
    (1 / (Fintype.card R : ℝ) ^ (J.card + 1))
  rw [← Finset.sum_add_sum_compl Y]
  have hHit : ∑ r ∈ Y, cylinderAcc O.toPMF (insert q J) (Function.update z q r)
      (hitTargetVecProg a y (cont r)) ≤
      (Y.card : ℝ) * (1 / (Fintype.card R : ℝ) ^ (J.card + 1)) :=
    (Finset.sum_le_sum fun r _ => by
      simpa only [O.toPMF_cylinder_toReal hJI', hcard'] using
        cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q r) _).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hMiss : ∑ r ∈ Yᶜ, cylinderAcc O.toPMF (insert q J) (Function.update z q r)
      (hitTargetVecProg a y (cont r)) ≤ (Fintype.card R : ℝ) * B :=
    (Finset.sum_le_sum fun r hr => by
      dsimp only [B]
      rw [← hcard']
      refine ih r (insert q J) hJI' (Function.update z q r) fun x hx => ?_
      rcases Finset.mem_insert.mp hx with hEq | hxJ
      · simpa [hEq] using Finset.mem_compl.mp hr
      · simpa [show (a, x) ≠ q from fun h => hqJ (h ▸ hxJ)] using hyJ x hxJ).trans
      ((Finset.sum_le_univ_sum_of_nonneg (f := fun _ : R => B) fun _ => by
        dsimp only [B]; positivity).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  refine (add_le_add hHit hMiss).trans_eq ?_
  dsimp only [B]
  rw [pow_succ]
  push_cast
  field_simp [hR_pos.ne']
  ring

/-- **Cylinder Target-Set Induction.** For an unfixed salt `a`, any `k`-query algorithm hits one
of `m` targets `y` on slice `a` with cylinder acceptance mass at most
`(|image y| * (k + 1) / |R|) * (1 / |R| ^ |J|)`. -/
private theorem cylinderAcc_hitTargetVec_le {P m : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed) (y : Fin m → R)
    {p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)} {k : ℕ} (hp : p.IsQueryBounded k) :
    ∀ (J : Finset (K × X)), Disjoint J O.fixed → ∀ (z : K × X → R),
      (∀ x : X, (a, x) ∈ J → z (a, x) ∉ Finset.univ.image y) →
      cylinderAcc O.toPMF J z (hitTargetVecProg a y p) ≤
        (((Finset.univ.image y).card * (k + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) *
          (1 / (Fintype.card R : ℝ) ^ J.card) := by
  set Y : Finset R := Finset.univ.image y
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  induction hp with
  | pure ix n => exact cylinderAcc_hitTargetVec_pure_le O ha y ix n
  | liftBind q cont n _ ih =>
    intro J hJI z hyJ
    cases q with
    | inl c =>
      rw [hitTargetVecProg_bind, cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      exact inv_mul_sum_fin_le c _ fun i => ih i J hJI z hyJ
    | inr q =>
      rw [hitTargetVecProg_bind]
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        exact (ih (O.vals q) J hJI z hyJ).trans (by gcongr; omega)
      · by_cases hqJ : q ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
          exact (ih (z q) J hJI z hyJ).trans (by gcongr; omega)
        · rw [cylinderAcc_split_coord O.toPMF z hqJ fun r => hitTargetVecProg a y (cont r)]
          by_cases hqa : q.1 = a
          · exact cylinderAcc_hitTargetVec_fresh_eq O y hJI z hyJ hqI hqJ cont ih
          · have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
            have hcard' : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
            set B : ℝ := (((Y.card * (n + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
              (1 / (Fintype.card R : ℝ) ^ (J.card + 1))
            refine (Finset.sum_le_sum (g := fun _ : R => B) fun r _ => by
              dsimp only [B]
              rw [← hcard']
              refine ih r (insert q J) hJI' (Function.update z q r) fun x hx => ?_
              have hne : (a, x) ≠ q := fun h => hqa (congrArg Prod.fst h.symm)
              simpa [hne] using hyJ x (Finset.mem_of_mem_insert_of_ne hx hne)).trans ?_
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            refine (show (Fintype.card R : ℝ) * B = (((Y.card * (n + 1) : ℕ) : ℝ) /
              (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) by
                dsimp only [B]
                rw [pow_succ]
                field_simp [hR_pos.ne']).trans_le (by gcongr; omega)

/-- Unfixed-salt target-hitting upper bound `m * (T + 1) / |R|`. -/
public theorem hitTargetVec_unfixed_le {P m T : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed) (y : Fin m → R)
    {p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)} (hp : p.IsQueryBounded T) :
    Pr[evalAgainstOracle O.toPMF (hitTargetVecProg a y p)] ≤
      ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have h1 := cylinderAcc_hitTargetVec_le O ha y hp ∅ (Finset.disjoint_empty_left _) O.vals
    (fun _ hx => absurd hx (Finset.notMem_empty _))
  simp only [cylinderAcc_empty, Finset.card_empty, pow_zero, div_one, mul_one] at h1
  have hYcard : (Finset.univ.image y).card ≤ m := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_image_le (s := Finset.univ) (f := y)
  exact h1.trans (by gcongr)

omit [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R] in
/-- Average a bounded quantity over uniform salts, charging `1` on fixed salts and `B` off them. -/
public theorem avg_over_salts_le [Nonempty K] {P : ℕ} (O : BitFixingOracle (K × X) R P)
    (f : K → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf1 : ∀ a, f a ≤ 1)
    (hfB : ∀ a, (∀ x : X, (a, x) ∉ O.fixed) → f a ≤ B) :
    (Fintype.card K : ℝ)⁻¹ * ∑ a : K, f a ≤ (P : ℝ) / (Fintype.card K : ℝ) + B := by
  classical
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  let fixedSalts : Finset K := O.fixed.image Prod.fst
  calc _ ≤ (Fintype.card K : ℝ)⁻¹ * ∑ a : K, ((if a ∈ fixedSalts then (1 : ℝ) else 0) + B) := by
        gcongr with a
        by_cases ha : a ∈ fixedSalts
        · rw [ite_eq_left ha]
          exact (hf1 a).trans (le_add_of_nonneg_right hB)
        · rw [ite_eq_right ha, zero_add]
          exact hfB a fun x hx => ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩)
    _ = (fixedSalts.card : ℝ) / (Fintype.card K : ℝ) + B := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
    _ ≤ (P : ℝ) / (Fintype.card K : ℝ) + B := by
        gcongr
        exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le

/-! ### Splicing, Slice Permutations, and Input-Hitting Bounds -/

omit [DecidableEq R] in
private theorem toPMF_eq_pi {P : ℕ} (O : BitFixingOracle (K × X) R P) :
    O.toPMF = Probability.PMF.pi fun q =>
      if q ∈ O.fixed then PMF.pure (O.vals q) else PMF.uniformOfFintype R := by
  classical
  let μ := Probability.PMF.pi fun q =>
    if q ∈ O.fixed then PMF.pure (O.vals q) else PMF.uniformOfFintype R
  ext H
  by_cases hH : ∀ q ∈ O.fixed, H q = O.vals q
  · have hcyl := O.toPMF_cylinder_toReal (J := O.fixedᶜ) disjoint_compl_left H
    have hset : O.toPMF.toOuterMeasure {H' | ∀ q ∈ O.fixedᶜ, H' q = H q} = O.toPMF H := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_eq_single H]
      · simp
      · intro H' _ hne
        by_cases hm : H' ∈ {H' | ∀ q ∈ O.fixedᶜ, H' q = H q}
        · have hnsupp : H' ∉ O.toPMF.support := fun hs => hne (funext fun q => by
            by_cases hq : q ∈ O.fixed
            · exact ((O.mem_support_toPMF_iff H').mp hs q hq).trans (hH q hq).symm
            · exact hm q (Finset.mem_compl.mpr hq))
          rw [Set.indicator_of_mem hm, (O.toPMF.apply_eq_zero_iff H').mpr hnsupp]
        · exact Set.indicator_of_notMem hm _
      · intro h; exact absurd (Finset.mem_univ _) h
    have hprod : μ H = ((Fintype.card R : ℝ≥0∞) ^ O.fixedᶜ.card)⁻¹ := by
      simp only [μ, Probability.PMF.pi_apply]
      calc _ = ∏ q : K × X, if q ∈ O.fixed then (1 : ℝ≥0∞) else (Fintype.card R : ℝ≥0∞)⁻¹ :=
            Finset.prod_congr rfl fun q _ => by
              by_cases hq : q ∈ O.fixed <;> simp [hq, hH, PMF.uniformOfFintype_apply]
        _ = ((Fintype.card R : ℝ≥0∞) ^ O.fixedᶜ.card)⁻¹ := by
            rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
              ← ENNReal.inv_pow, show Finset.univ.filter (· ∉ O.fixed) = O.fixedᶜ by ext; simp]
    rw [hset] at hcyl
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      (hcyl.trans ?_)
    rw [hprod, one_div]
    ennreal_to_real
  · rw [(O.toPMF.apply_eq_zero_iff H).mpr fun hs => hH ((O.mem_support_toPMF_iff H).mp hs)]
    push Not at hH
    obtain ⟨q, hq, hne⟩ := hH
    exact (Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq, hne])).symm

/-- Splice two oracles: take `H1` on `{(a, x) | x in S}` and `H2` everywhere else. -/
private def spliceOracle (a : K) (S : Finset X) (H₁ H₂ : K × X → R) : K × X → R :=
  fun q => if q.1 = a ∧ q.2 ∈ S then H₁ q else H₂ q

omit [Fintype R] [Nonempty R] [DecidableEq R] in
private theorem pi_splice_eq [Finite R] (p : K × X → PMF R) (a : K) (S : Finset X) :
    ((Probability.PMF.pi p).bind fun H₁ =>
      (Probability.PMF.pi p).map fun H₂ => spliceOracle a S H₁ H₂) = Probability.PMF.pi p := by
  classical
  have : Fintype R := Fintype.ofFinite R
  ext H
  simp only [PMF.bind_apply, PMF.map_apply, Probability.PMF.pi_apply, tsum_fintype]
  let f₁ : (K × X) → R → ℝ≥0∞ := fun q r =>
    if q.1 = a ∧ q.2 ∈ S then (if H q = r then p q r else 0) else p q r
  let f₂ : (K × X) → R → ℝ≥0∞ := fun q r =>
    if q.1 = a ∧ q.2 ∈ S then p q r else (if H q = r then p q r else 0)
  calc _ = (∑ H₁ : K × X → R, ∏ q, f₁ q (H₁ q)) * (∑ H₂ : K × X → R, ∏ q, f₂ q (H₂ q)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun H₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun H₂ _ => ?_
        by_cases hEq : H = spliceOracle a S H₁ H₂
        · rw [ite_eq_left hEq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun q _ => ?_
          have hq := congrFun hEq q
          by_cases hqS : q.1 = a ∧ q.2 ∈ S <;>
            simp [f₁, f₂, spliceOracle, hqS] at hq ⊢ <;> simp [hq]
        · rw [ite_eq_right hEq, mul_zero]
          have ⟨q, hq⟩ : ∃ q, H q ≠ spliceOracle a S H₁ H₂ q := by
            by_contra h
            exact hEq (funext fun q => by_contra fun hne => h ⟨q, hne⟩)
          by_cases hqS : q.1 = a ∧ q.2 ∈ S
          · symm
            exact mul_eq_zero.mpr (Or.inl (Finset.prod_eq_zero (Finset.mem_univ q) (by
              simp only [f₁, hqS, and_self, ite_true]
              exact ite_eq_right (by simpa [spliceOracle, hqS] using hq))))
          · symm
            exact mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_univ q) (by
              simp only [f₂, hqS, ite_false]
              exact ite_eq_right (by simpa [spliceOracle, hqS] using hq))))
    _ = ∏ q, p q (H q) := by
        rw [← Fintype.prod_sum f₁, ← Fintype.prod_sum f₂, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        have htsum : ∑ x : R, p q x = 1 := by simpa [tsum_fintype] using (p q).tsum_coe
        by_cases hqS : q.1 = a ∧ q.2 ∈ S <;> simp [f₁, f₂, hqS, htsum]

omit [DecidableEq R] in
/-- Splicing two independent draws from `O.toPMF` along any slice subset preserves `O.toPMF`. -/
private theorem toPMF_splice_eq {P : ℕ} (O : BitFixingOracle (K × X) R P) (a : K) (S : Finset X) :
    (O.toPMF.bind fun H₁ => O.toPMF.map fun H₂ => spliceOracle a S H₁ H₂) = O.toPMF := by
  rw [toPMF_eq_pi O]
  exact pi_splice_eq _ a S

/-- Permute the `X`-coordinates of slice `a` inside an oracle `K x X -> R`. -/
private def permSlice (a : K) (π : Equiv.Perm X) : (K × X → R) ≃ (K × X → R) where
  toFun H q := if q.1 = a then H (a, π q.2) else H q
  invFun H q := if q.1 = a then H (a, π.symm q.2) else H q
  left_inv H := funext fun ⟨k, x⟩ => by by_cases hk : k = a <;> simp [hk]
  right_inv H := funext fun ⟨k, x⟩ => by by_cases hk : k = a <;> simp [hk]

omit [DecidableEq R] in
private theorem toPMF_apply_permSlice {P : ℕ} (O : BitFixingOracle (K × X) R P) {a : K}
    (ha : ∀ x : X, (a, x) ∉ O.fixed) (π : Equiv.Perm X) (H : K × X → R) :
    O.toPMF (permSlice a π H) = O.toPMF H := by
  let qEquiv : (K × X) ≃ (K × X) :=
    { toFun := fun q => if q.1 = a then (a, π q.2) else q
      invFun := fun q => if q.1 = a then (a, π.symm q.2) else q
      left_inv := fun ⟨k, x⟩ => by by_cases hk : k = a <;> simp [hk]
      right_inv := fun ⟨k, x⟩ => by by_cases hk : k = a <;> simp [hk] }
  rw [toPMF_eq_pi O]
  simp only [Probability.PMF.pi_apply]
  refine Fintype.prod_equiv qEquiv _ _ fun ⟨k, x⟩ => ?_
  by_cases hk : k = a
  · subst hk
    simp [qEquiv, permSlice, ha]
  · simp [qEquiv, permSlice, hk]

/-- Execute `p` while intercepting any query `(a, x)` with `x in S` by returning `onHit`, and
finishing with `onDone ix` on the final output `ix`. -/
private noncomputable def guardInputProg {m : ℕ} (a : K) (S : Finset X) (onHit : Bool)
    (onDone : Fin m × X → ProbOracleComp (fun _ : K × X => R) Bool) :
    ProbOracleComp (fun _ : K × X => R) (Fin m × X) → ProbOracleComp (fun _ : K × X => R) Bool
  | .pure ix => onDone ix
  | .liftBind (.inl c) cont => .liftBind (.inl c) fun r => guardInputProg a S onHit onDone (cont r)
  | .liftBind (.inr q) cont =>
      if q.1 = a ∧ q.2 ∈ S then pure onHit
      else .liftBind (.inr q) fun r => guardInputProg a S onHit onDone (cont r)

/-- Monitor whether a program queries `(a, x)` with `x in S` or outputs `ix.2 in S`. -/
public noncomputable def hitInputProg {m : ℕ} (a : K) (S : Finset X)
    (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    ProbOracleComp (fun _ : K × X => R) Bool :=
  guardInputProg a S true (fun ix => pure (decide (ix.2 ∈ S))) p

/-- Run `hitTargetVecProg a y p` while aborting with `false` on any query or output in `S`. -/
private noncomputable def avoidInputHitTargetProg {m : ℕ} (a : K) (S : Finset X) (y : Fin m → R)
    (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    ProbOracleComp (fun _ : K × X => R) Bool :=
  guardInputProg a S false (fun ix =>
    if ix.2 ∈ S then pure false
    else do let r ← ProbOracleComp.query (a, ix.2); return decide (r = y ix.1)) p

omit [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R]
  [Nonempty R] [DecidableEq R] in
private theorem prob_run_liftBind_inl (c : ℕ)
    (cont : probOracleSpec (fun _ : K × X => R) (Sum.inl c) →
      ProbOracleComp (fun _ : K × X => R) Bool) (H : K × X → R) :
    Pr[ProbOracleComp.run (PFunctor.FreeM.liftBind (Sum.inl c) cont) fun x => pure (H x)] =
      ((c + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (c + 1),
        Pr[ProbOracleComp.run (cont i) fun x => pure (H x)] :=
  prob_run_query_inl c cont H

omit [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R]
  [Nonempty R] [DecidableEq R] in
private theorem prob_run_liftBind_inr (q : K × X)
    (cont : probOracleSpec (fun _ : K × X => R) (Sum.inr q) →
      ProbOracleComp (fun _ : K × X => R) Bool) (H : K × X → R) :
    Pr[ProbOracleComp.run (PFunctor.FreeM.liftBind (Sum.inr q) cont) fun x => pure (H x)] =
      Pr[ProbOracleComp.run (cont (H q)) fun x => pure (H x)] :=
  prob_run_query_inr q cont H

omit [Fintype K] [Fintype X] [Fintype R] [Nonempty R] [DecidableEq R] in
private theorem run_guardInputProg_splice {m : ℕ} (a : K) (S : Finset X) (onHit : Bool)
    (onDone : Fin m × X → ProbOracleComp (fun _ : K × X => R) Bool) (H₁ H₂ : K × X → R)
    (hDone : ∀ ix, (onDone ix).run (fun q => pure (spliceOracle a S H₁ H₂ q)) =
      (onDone ix).run (fun q => pure (H₂ q)))
    (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    (guardInputProg a S onHit onDone p).run (fun q => pure (spliceOracle a S H₁ H₂ q)) =
      (guardInputProg a S onHit onDone p).run (fun q => pure (H₂ q)) := by
  induction p with
  | pure ix => exact hDone ix
  | liftBind q cont ih =>
    cases q with
    | inl c => exact congrArg (ProbComp.unifFin c >>= ·) (funext ih)
    | inr q =>
      simp only [guardInputProg]
      split_ifs with hq
      · rfl
      · change pure (spliceOracle a S H₁ H₂ q) >>= _ = pure (H₂ q) >>= _
        simp only [spliceOracle, ite_eq_right hq, pure_bind]
        exact ih (H₂ q)

omit [Fintype K] [Fintype X] [Fintype R] [Nonempty R] in
/-- Bad-event / good-event split for `hitTargetVecProg` against an input set `S`. -/
private theorem prob_hitTargetVec_split {m : ℕ} (a : K) (S : Finset X) (y : Fin m → R)
    (H : K × X → R) (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    Pr[(hitTargetVecProg a y p).run fun q => pure (H q)] ≤
      Pr[(hitInputProg a S p).run fun q => pure (H q)] +
        Pr[(avoidInputHitTargetProg a S y p).run fun q => pure (H q)] ∧
    Pr[(avoidInputHitTargetProg a S y p).run fun q => pure (H q)] ≤
      Pr[(hitTargetVecProg a y p).run fun q => pure (H q)] := by
  induction p with
  | pure ix =>
    simp only [hitTargetVecProg, hitInputProg, avoidInputHitTargetProg, guardInputProg]
    by_cases hx : ix.2 ∈ S
    · simp only [hx, decide_true, ite_true, run_pure, ProbComp.eval_pure, PMF.pure_apply,
        Bool.true_eq_false, ite_false, ENNReal.toReal_one, ENNReal.toReal_zero, add_zero]
      exact ⟨Probability.PMF.toReal_apply_le_one _ _, ENNReal.toReal_nonneg⟩
    · simp [hx, run_query, run_pure, ProbComp.eval_pure]
  | liftBind q cont ih =>
    cases q with
    | inl c =>
      simp only [hitInputProg, avoidInputHitTargetProg, guardInputProg]
      rw [show hitTargetVecProg a y (PFunctor.FreeM.liftBind (Sum.inl c) cont) =
          PFunctor.FreeM.liftBind (Sum.inl c) fun r => hitTargetVecProg a y (cont r) from rfl,
        prob_run_liftBind_inl, prob_run_liftBind_inl, prob_run_liftBind_inl,
        ← mul_add, ← Finset.sum_add_distrib]
      exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => (ih r).1) (by positivity),
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => (ih r).2) (by positivity)⟩
    | inr q =>
      simp only [hitInputProg, avoidInputHitTargetProg, guardInputProg]
      split_ifs with hq
      · simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false,
          ENNReal.toReal_one, ENNReal.toReal_zero, add_zero]
        exact ⟨Probability.PMF.toReal_apply_le_one _ _, ENNReal.toReal_nonneg⟩
      · rw [show hitTargetVecProg a y (PFunctor.FreeM.liftBind (Sum.inr q) cont) =
            PFunctor.FreeM.liftBind (Sum.inr q) fun r => hitTargetVecProg a y (cont r) from rfl,
          prob_run_liftBind_inr, prob_run_liftBind_inr, prob_run_liftBind_inr]
        exact ih (H q)

omit [Fintype K] [Fintype X] [Fintype R] [Nonempty R] [DecidableEq R] in
/-- Union bound for `hitInputProg` across elements of `S`. -/
private theorem prob_hitInputProg_le_sum {m : ℕ} (a : K) (S : Finset X) (H : K × X → R)
    (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    Pr[(hitInputProg a S p).run fun q => pure (H q)] ≤
      ∑ x ∈ S, Pr[(hitInputProg a {x} p).run fun q => pure (H q)] := by
  induction p with
  | pure ix =>
    simp only [hitInputProg, guardInputProg, run_pure, ProbComp.eval_pure, PMF.pure_apply,
      Finset.mem_singleton]
    by_cases hx : ix.2 ∈ S
    · rw [decide_eq_true hx, ite_eq_left rfl, ENNReal.toReal_one]
      have h1 : (1 : ℝ) = (PMF.pure (decide (ix.2 = ix.2)) true).toReal := by simp
      exact h1 ▸ Finset.single_le_sum (f := fun x => (PMF.pure (decide (ix.2 = x)) true).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) hx
    · simp only [decide_eq_false hx, Bool.true_eq_false, ite_false, ENNReal.toReal_zero]
      exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  | liftBind q cont ih =>
    cases q with
    | inl c =>
      simp only [hitInputProg, guardInputProg]
      simp_rw [prob_run_liftBind_inl]
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ih r) (by positivity)
    | inr q =>
      simp only [hitInputProg, guardInputProg]
      let g (x : X) : ℝ := Pr[ProbOracleComp.run
        (if q.1 = a ∧ q.2 ∈ ({x} : Finset X) then pure true else
          PFunctor.FreeM.liftBind (Sum.inr q) fun r => hitInputProg a {x} (cont r))
        fun d => pure (H d)]
      change _ ≤ ∑ x ∈ S, g x
      by_cases hq : q.1 = a ∧ q.2 ∈ S
      · rw [ite_eq_left hq, run_pure, ProbComp.eval_pure, PMF.pure_apply, ite_eq_left rfl,
          ENNReal.toReal_one]
        have hg : g q.2 = 1 := by simp [g, hq.1]
        exact hg ▸ Finset.single_le_sum (f := g) (fun _ _ => ENNReal.toReal_nonneg) hq.2
      · rw [ite_eq_right hq, prob_run_liftBind_inr]
        refine (ih (H q)).trans_eq (Finset.sum_congr rfl fun x hx => ?_)
        have hqx : ¬ (q.1 = a ∧ q.2 ∈ ({x} : Finset X)) := fun ⟨h1, h2⟩ =>
          hq ⟨h1, (Finset.mem_singleton.mp h2) ▸ hx⟩
        dsimp only [g]
        rw [ite_eq_right hqx, prob_run_liftBind_inr]

omit [Fintype K] [Fintype R] [Nonempty R] [DecidableEq R] in
/-- A `k`-query algorithm hits at most `k + 1` singleton targets in sum over `X`. -/
private theorem sum_prob_hitInputProg_singleton_le {m k : ℕ} (a : K) (H : K × X → R)
    {p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)} (hp : p.IsQueryBounded k) :
    ∑ x : X, Pr[(hitInputProg a {x} p).run fun q => pure (H q)] ≤ ((k + 1 : ℕ) : ℝ) := by
  induction hp with
  | pure ix n =>
    change ∑ x : X, Pr[(hitInputProg a {x} (PFunctor.FreeM.pure ix)).run fun q => pure (H q)] ≤ _
    simp only [hitInputProg, guardInputProg, Finset.mem_singleton, run_pure, ProbComp.eval_pure,
      PMF.pure_apply]
    rw [Finset.sum_eq_single ix.2]
    · simp only [decide_true, ite_true, ENNReal.toReal_one]
      exact_mod_cast Nat.succ_pos n
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | liftBind q cont n _ ih =>
    cases q with
    | inl c =>
      simp only [Sum.elim_inl, add_zero]
      have hstep (x : X) := prob_run_liftBind_inl c (fun r => hitInputProg a {x} (cont r)) H
      simp_rw [show ∀ x : X, Pr[(hitInputProg a {x} (OracleComp.query (Sum.inl c) >>= cont)).run
        fun d => pure (H d)] = _ from hstep, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      exact inv_mul_sum_fin_le c _ ih
    | inr q =>
      simp only [Sum.elim_inr]
      let g (x : X) : ℝ := Pr[ProbOracleComp.run
        (if q.1 = a ∧ q.2 = x then pure true
          else PFunctor.FreeM.liftBind (Sum.inr q) fun r => hitInputProg a {x} (cont r))
        fun d => pure (H d)]
      have hunf (x : X) : Pr[(hitInputProg a {x} (OracleComp.query (Sum.inr q) >>= cont)).run
          fun d => pure (H d)] = g x := by
        change Pr[(hitInputProg a {x} (PFunctor.FreeM.liftBind (Sum.inr q) cont)).run _] = g x
        simp [hitInputProg, guardInputProg, g]
      simp_rw [hunf]
      by_cases hqa : q.1 = a
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.2)]
        have hq2 : g q.2 = 1 := by simp [g, hqa]
        have hrest : ∑ x ∈ Finset.univ.erase q.2, g x ≤ ((n + 1 : ℕ) : ℝ) :=
          (Finset.sum_congr rfl fun x hx => by
            dsimp only [g]
            rw [ite_eq_right (fun h => Finset.ne_of_mem_erase hx h.2.symm), prob_run_liftBind_inr]
            ).trans_le
            ((Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans (ih (H q)))
        rw [hq2]
        cast_linarith
      · exact ((Finset.sum_congr rfl fun x _ => by
          dsimp only [g]
          rw [ite_eq_right (fun h => hqa h.1), prob_run_liftBind_inr]).trans_le
          (ih (H q))).trans (by cast_linarith)

/-- Cyclic shift permutation on a finite nonempty type `X` via `ZMod (Fintype.card X)`. -/
private noncomputable def shiftPerm [Nonempty X] (d : ZMod (Fintype.card X)) : Equiv.Perm X :=
  have : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  let e : X ≃ ZMod (Fintype.card X) := (Fintype.equivFin X).trans (ZMod.finEquiv _).toEquiv
  (e.trans (Equiv.addRight d)).trans e.symm

omit [Fintype K] [Fintype R] [Nonempty R] [DecidableEq R] in
/-- Averaging `hitInputProg` over cyclic shifts of `X` yields at most `|S| * (T + 1) / |X|`. -/
private theorem hitInputProg_avg_shift_le [Nonempty X] {m T : ℕ} (a : K) (S : Finset X)
    (H₂ : K × X → R) {p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)}
    (hp : p.IsQueryBounded T) :
    (Fintype.card X : ℝ)⁻¹ * ∑ d : ZMod (Fintype.card X),
      Pr[(hitInputProg a (S.image (shiftPerm d).symm) p).run fun q => pure (H₂ q)] ≤
      ((S.card * (T + 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  have : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  let e : X ≃ ZMod (Fintype.card X) := (Fintype.equivFin X).trans (ZMod.finEquiv _).toEquiv
  calc _ ≤ (Fintype.card X : ℝ)⁻¹ * ∑ d : ZMod (Fintype.card X), ∑ x₀ ∈ S,
          Pr[(hitInputProg a {(shiftPerm d).symm x₀} p).run fun q => pure (H₂ q)] := by
        gcongr with d
        exact (prob_hitInputProg_le_sum a _ H₂ p).trans_eq
          (Finset.sum_image fun x _ y _ h => (shiftPerm d).symm.injective h)
    _ = (Fintype.card X : ℝ)⁻¹ * ∑ x₀ ∈ S, ∑ x : X,
          Pr[(hitInputProg a {x} p).run fun q => pure (H₂ q)] := by
        rw [Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun x₀ _ =>
          Fintype.sum_equiv ((Equiv.subLeft (e x₀)).trans e.symm) _ _ fun d => ?_)
        have hpt : (shiftPerm d).symm x₀ = e.symm (e x₀ - d) := by
          simp [shiftPerm, e, sub_eq_add_neg]
        rw [hpt]
        rfl
    _ ≤ ((S.card * (T + 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
          sum_prob_hitInputProg_singleton_le a H₂ hp) (by positivity)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_eq_div, Nat.cast_mul])

omit [DecidableEq R] in
/-- Simultaneous cyclic shift of `xs` and slice `a` preserves the joint expectation over
`(xs, H1, H2)`. -/
private theorem sum_hitInputProg_shift_eq [Nonempty X] {P m : ℕ}
    (O : BitFixingOracle (K × X) R P) {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed)
    (B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X))
    (d : ZMod (Fintype.card X)) :
    (∑ xs : Fin m → X, ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
      ∑ H₂ : K × X → R, (O.toPMF H₂).toReal *
        Pr[(hitInputProg a (Finset.univ.image xs)
          (B (a, fun i => H₁ (a, xs i)))).run fun q => pure (H₂ q)]) =
    ∑ xs : Fin m → X, ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
      ∑ H₂ : K × X → R, (O.toPMF H₂).toReal *
        Pr[(hitInputProg a ((Finset.univ.image xs).image (shiftPerm d).symm)
          (B (a, fun i => H₁ (a, xs i)))).run fun q => pure (H₂ q)] := by
  classical
  let xsEquiv : (Fin m → X) ≃ (Fin m → X) := Equiv.piCongrRight fun _ => (shiftPerm d).symm
  refine (Fintype.sum_equiv xsEquiv _ _ fun xs =>
    Fintype.sum_equiv (permSlice a (shiftPerm d)) _ _ fun H₁ => ?_).symm
  have hy : (fun i => permSlice a (shiftPerm d) H₁ (a, xsEquiv xs i)) =
      (fun i => H₁ (a, xs i)) := funext fun i => by simp [permSlice, xsEquiv]
  have hImg : Finset.univ.image (xsEquiv xs) =
      (Finset.univ.image xs).image (shiftPerm d).symm := by ext x; simp [xsEquiv]
  rw [toPMF_apply_permSlice O ha (shiftPerm d) H₁, hy, hImg]

omit [DecidableEq R] in
/-- On an unfixed salt `a`, averaging over uniform `xs : Fin m -> X` and independent
`H1, H2 <- O.toPMF`, any `T`-query algorithm receiving `y i := H1 (a, xs i)` hits
`Finset.univ.image xs` on `H2` with probability at most `m * (T + 1) / |X|`. -/
public theorem hitInputProg_avg_le [Nonempty X] {P m T : ℕ}
    (O : BitFixingOracle (K × X) R P) {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed)
    (B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Fintype.card (Fin m → X) : ℝ)⁻¹ * ∑ xs : Fin m → X,
      ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
        ∑ H₂ : K × X → R, (O.toPMF H₂).toReal *
          Pr[(hitInputProg a (Finset.univ.image xs) (B (a, fun i => H₁ (a, xs i)))).run
            fun q => pure (H₂ q)] ≤
      ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  classical
  have : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hXS_pos : (0 : ℝ) < Fintype.card (Fin m → X) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → X)
  let F (d : ZMod (Fintype.card X)) (xs : Fin m → X) (H₁ H₂ : K × X → R) : ℝ :=
    Pr[(hitInputProg a ((Finset.univ.image xs).image (shiftPerm d).symm)
      (B (a, fun i => H₁ (a, xs i)))).run fun q => pure (H₂ q)]
  have hF0 (xs : Fin m → X) (H₁ H₂ : K × X → R) :
      F 0 xs H₁ H₂ = Pr[(hitInputProg a (Finset.univ.image xs)
        (B (a, fun i => H₁ (a, xs i)))).run fun q => pure (H₂ q)] := by
    have h0 : (shiftPerm (X := X) 0).symm = Equiv.refl X := by
      ext x
      have h1 : (Equiv.symm (1 : Equiv.Perm (ZMod (Fintype.card X)))) = 1 := rfl
      simp only [shiftPerm, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.addRight_zero,
        Equiv.refl_apply, h1]
      simp
    simp [F, h0]
  have hinv (d : ZMod (Fintype.card X)) :
      (∑ xs : Fin m → X, ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
        ∑ H₂ : K × X → R, (O.toPMF H₂).toReal * F 0 xs H₁ H₂) =
      ∑ xs : Fin m → X, ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
        ∑ H₂ : K × X → R, (O.toPMF H₂).toReal * F d xs H₁ H₂ := by
    simpa only [hF0] using sum_hitInputProg_shift_eq O ha B d
  simp_rw [← hF0]
  calc _ = (Fintype.card X : ℝ)⁻¹ * ∑ d : ZMod (Fintype.card X),
            ((Fintype.card (Fin m → X) : ℝ)⁻¹ * ∑ xs : Fin m → X, ∑ H₁ : K × X → R,
              (O.toPMF H₁).toReal * ∑ H₂ : K × X → R, (O.toPMF H₂).toReal * F d xs H₁ H₂) := by
          simp_rw [← hinv]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            show (Fintype.card (ZMod (Fintype.card X)) : ℝ) = Fintype.card X by simp,
            ← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul]
    _ = (Fintype.card (Fin m → X) : ℝ)⁻¹ * ∑ xs : Fin m → X, ∑ H₁ : K × X → R,
          (O.toPMF H₁).toReal * ∑ H₂ : K × X → R, (O.toPMF H₂).toReal *
            ((Fintype.card X : ℝ)⁻¹ * ∑ d : ZMod (Fintype.card X), F d xs H₁ H₂) := by
          rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun xs _ => ?_)
          rw [← sum_mul_scalar_sum_comm]
          exact Finset.sum_congr rfl fun H₁ _ => congrArg _ (sum_mul_scalar_sum_comm ..).symm
    _ ≤ (Fintype.card (Fin m → X) : ℝ)⁻¹ * ∑ _xs : Fin m → X, ∑ H₁ : K × X → R,
          (O.toPMF H₁).toReal * ∑ H₂ : K × X → R, (O.toPMF H₂).toReal *
            (((m * (T + 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) := by
          gcongr with xs _ H₁ _ H₂ _
          refine (hitInputProg_avg_shift_le a (Finset.univ.image xs) H₂ (hB _)).trans ?_
          have hScard : (Finset.univ.image xs).card ≤ m := by
            simpa [Finset.card_univ, Fintype.card_fin] using
              Finset.card_image_le (s := Finset.univ) (f := xs)
          gcongr
    _ = ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
          simp only [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hXS_pos.ne', one_mul]

/-- Per-tuple splicing decomposition on an unfixed salt `a`. -/
public theorem hitTargetVec_splice_bound {P m T : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed) (xs : Fin m → X)
    (B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (∑ H : K × X → R, (O.toPMF H).toReal *
      Pr[(hitTargetVecProg a (fun i => H (a, xs i)) (B (a, fun i => H (a, xs i)))).run
        fun q => pure (H q)]) ≤
    (∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
      ∑ H₂ : K × X → R, (O.toPMF H₂).toReal *
        Pr[(hitInputProg a (Finset.univ.image xs) (B (a, fun i => H₁ (a, xs i)))).run
          fun q => pure (H₂ q)]) +
    ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  let S := Finset.univ.image xs
  let tgt (H : K × X → R) : Fin m → R := fun i => H (a, xs i)
  let hit (H₁ H₂ : K × X → R) : ℝ := Pr[(hitInputProg a S (B (a, tgt H₁))).run fun q => pure (H₂ q)]
  let av (H₁ H₂ : K × X → R) : ℝ :=
    Pr[(avoidInputHitTargetProg a S (tgt H₁) (B (a, tgt H₁))).run fun q => pure (H₂ q)]
  have hsp := congrArg (fun ν : PMF (K × X → R) =>
    Pr[ν.bind fun H => ProbComp.eval
      ((hitTargetVecProg a (tgt H) (B (a, tgt H))).run fun q => pure (H q))])
    (toPMF_splice_eq O a S).symm
  simp only [pmf_norm, Probability.PMF.bind_apply_toReal] at hsp
  have hsp_y (H₁ H₂ : K × X → R) : tgt (spliceOracle a S H₁ H₂) = tgt H₁ :=
    funext fun i => by
      simp only [tgt, spliceOracle, S, Finset.mem_image, Finset.mem_univ, true_and]
      exact ite_eq_left ⟨i, rfl⟩
  simp_rw [hsp_y] at hsp
  change (∑ H : K × X → R, (O.toPMF H).toReal *
    Pr[(hitTargetVecProg a (tgt H) (B (a, tgt H))).run fun q => pure (H q)]) ≤ _
  rw [hsp]
  calc _ ≤ ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
          ((∑ H₂ : K × X → R, (O.toPMF H₂).toReal * hit H₁ H₂) +
            ∑ H₂ : K × X → R, (O.toPMF H₂).toReal * av H₁ H₂) := by
        refine Finset.sum_le_sum fun H₁ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun H₂ _ => by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 := run_guardInputProg_splice a S true (fun ix => pure (decide (ix.2 ∈ S)))
            H₁ H₂ (fun _ => rfl) (B (a, tgt H₁))
          have h2 := run_guardInputProg_splice a S false
            (fun ix => if ix.2 ∈ S then pure false else
              do let r ← ProbOracleComp.query (a, ix.2); return decide (r = tgt H₁ ix.1))
            H₁ H₂ (fun ix => by split_ifs with hx <;> simp [run_query, spliceOracle, hx])
            (B (a, tgt H₁))
          change _ ≤ Pr[(guardInputProg a S true _ _).run _] +
            Pr[(guardInputProg a S false _ _).run _]
          rw [← h1, ← h2]
          exact (prob_hitTargetVec_split a S (tgt H₁) (spliceOracle a S H₁ H₂) _).1
    _ ≤ _ := by
        simp_rw [mul_add (R := ℝ), Finset.sum_add_distrib]
        refine add_le_add le_rfl ?_
        calc _ ≤ ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
                (((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by
              gcongr with H₁ _
              refine (Finset.sum_le_sum fun H₂ _ => mul_le_mul_of_nonneg_left
                (prob_hitTargetVec_split a S (tgt H₁) H₂ _).2 ENNReal.toReal_nonneg).trans ?_
              simpa only [evalAgainstOracle, Probability.PMF.bind_apply_toReal] using
                hitTargetVec_unfixed_le O ha (tgt H₁) (hB _)
          _ = ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
              rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

end Helpers

end Cslib.Crypto.AIROM.SaltedMultiTarget.Internal
