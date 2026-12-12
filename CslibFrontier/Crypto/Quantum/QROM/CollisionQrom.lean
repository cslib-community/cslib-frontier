/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
import CslibFrontier.Crypto.Quantum.QROM.PreimageQrom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QROM Collision-Resistance Bounds via Zhandry's Compressed Oracle

Derives concrete collision-resistance bounds in the Quantum Random Oracle Model (QROM) from
Zhandry's compressed standard oracle (`CslibFrontier.Crypto.Quantum.QROM.CompressedOracle`) and the
bad/good database splitting lemma (`qrom_bad_good_split_bound` in
`CslibFrontier.Crypto.Quantum.QROM.PreimageQrom`):

Any `q`-query quantum algorithm (`QuantumOracleAlg`: fixed query count `q`, additive oracle
`addStep`, finite domain `ι`, finite `[AddCommGroup Y]`, subnormalized initial state `‖A.init‖ ≤ 1`)
finds distinct colliding inputs `x₁ ≠ x₂` with `H x₁ = H x₂` with probability at most
`6 * (q * √q + 2)² / |Y| ≤ (12 * q³ + 48) / |Y|`. This asymptotic `O(q³ / |Y|)` QROM lower bound
(proved via Zhandry's compressed-oracle method [Zhandry2019]) matches the `O(|Y|^{1/3})` quantum
collision-finding algorithm of Brassard, Høyer, and Tapp [BHT1998]. These are unverified-locator
compressed-oracle bounds (whose explicit constants differ from `[Zhandry2019]`'s exact constant)
without a `register_result` entry pending independent source verification.

## Main results

* `Cslib.Crypto.QROM.qrom_collision_bound`: `6 * (q * √q + 2)² / |Y|` QROM collision bound.
* `Cslib.Crypto.QROM.qrom_collision_bound_cubic`: `(12 * q³ + 48) / |Y|` cubic corollary.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [G. Brassard, P. Høyer, A. Tapp, *Quantum Cryptanalysis of Hash and Claw-Free
  Functions*][BHT1998], LATIN 1998, LNCS 1380, pp. 163–169 (matching quantum algorithm;
  locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

section Collision

private def BadColl {ι Y : Type*} (D : OracleDB ι Y) : Prop :=
  ∃ x₁ x₂ : ι, x₁ ≠ x₂ ∧ ∃ y : Y, D x₁ = some y ∧ D x₂ = some y

private def HitColl {ι Y W : Type*} (outX₁ outX₂ : ι × Y × W → ι)
    (p : (ι × Y × W) × OracleDB ι Y) : Prop :=
  outX₁ p.1 ≠ outX₂ p.1 ∧ ∃ y : Y, p.2 (outX₁ p.1) = some y ∧ p.2 (outX₂ p.1) = some y

private theorem badColl_stable {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (x : ι) (D : OracleDB ι Y) (hcard : (dbSupport D).card ≤ t) :
    ∃ F : Finset Y, (F.card : ℝ) ≤ (t : ℝ) ∧
      ((∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ BadColl (Function.update D x d)) ∨
       (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → BadColl (Function.update D x d))) := by
  classical
  by_cases hex : ∃ x₁ x₂ : ι, x₁ ≠ x₂ ∧ x₁ ≠ x ∧ x₂ ≠ x ∧
      ∃ y : Y, D x₁ = some y ∧ D x₂ = some y
  · refine ⟨∅, by simp only [card_empty, Nat.cast_zero, Nat.cast_nonneg], Or.inr fun d _ => ?_⟩
    obtain ⟨x₁, x₂, h12, h1x, h2x, y, hD1, hD2⟩ := hex
    exact ⟨x₁, x₂, h12, y, by rw [Function.update_of_ne h1x, hD1],
      by rw [Function.update_of_ne h2x, hD2]⟩
  · let F : Finset Y := ((dbSupport D).erase x).biUnion fun j =>
      match D j with | none => ∅ | some y => {y}
    have hF_card : F.card ≤ (dbSupport D).card :=
      card_biUnion_le.trans <| (sum_le_sum (g := fun _ => 1) fun j _ => by
        cases D j <;> simp only [card_empty, card_singleton, Nat.zero_le, le_rfl]).trans <| by
          rw [sum_const, smul_eq_mul, mul_one]
          exact card_erase_le
    have hF_mem {j : ι} {y : Y} (hjx : j ≠ x) (hDj : D j = some y) : y ∈ F :=
      mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hjx, mem_filter.mpr
        ⟨mem_univ _, by simp only [hDj, ne_eq, reduceCtorEq, not_false_eq_true]⟩⟩,
        by simp only [hDj, mem_singleton]⟩
    refine ⟨F, by exact_mod_cast hF_card.trans hcard,
      Or.inl fun d hd ⟨x₁, x₂, h12, y, h1, h2⟩ => ?_⟩
    by_cases h1x : x₁ = x
    · subst h1x
      rw [Function.update_self] at h1
      rw [Function.update_of_ne h12.symm] at h2
      exact hd y (hF_mem h12.symm h2) h1
    · by_cases h2x : x₂ = x
      · subst h2x
        rw [Function.update_of_ne h1x] at h1
        rw [Function.update_self] at h2
        exact hd y (hF_mem h1x h1) h2
      · rw [Function.update_of_ne h1x] at h1
        rw [Function.update_of_ne h2x] at h2
        exact hex ⟨x₁, x₂, h12, h1x, h2x, y, h1, h2⟩

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
  [Fintype W] [AddCommGroup Y]

private theorem decompAll_eq_decompRestTwo_comp
    {x₁ x₂ : ι} (h12 : x₁ ≠ x₂) (ψ : JointState ι Y W) :
    decompAll ψ =
      decompList (((univ : Finset ι).erase x₁).erase x₂).toList
        (decompSlot x₂ (decompSlot x₁ ψ)) := by
  let Srest : Finset ι := ((univ : Finset ι).erase x₁).erase x₂
  have hnd : (x₁ :: x₂ :: Srest.toList).Nodup := by
    simp only [Srest, List.nodup_cons, List.mem_cons, Finset.mem_toList, mem_erase, h12, ne_eq,
      not_true_eq_false, false_and, and_false, or_self, not_false_eq_true, Finset.nodup_toList,
      and_self]
  have hperm : (univ : Finset ι).toList.Perm (x₁ :: x₂ :: Srest.toList) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr fun z => by
      simp only [Srest, Finset.mem_toList, mem_univ, List.mem_cons, mem_erase, ne_eq, and_true,
        true_iff]
      tauto
  rw [decompAll_eq_decompList, decompList_perm hperm, decompList_cons, decompList_cons]

open Classical in
private theorem norm_hitColl_slice_le
    (outX₁ outX₂ : ι × Y × W → ι) (φ : JointState ι Y W)
    (hgood : ∀ a D, BadColl D → φ.ofLp (a, D) = 0) (a : ι × Y × W) :
    ‖projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ)‖ ≤
      2 * Real.sqrt (2 / (Fintype.card Y : ℝ)) *
        ‖projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => p.1 = a) φ‖ := by
  by_cases hne : outX₁ a ≠ outX₂ a
  · let x₁ := outX₁ a
    let x₂ := outX₂ a
    let P : (ι × Y × W) × OracleDB ι Y → Prop := fun p => ∃ y, p.2 x₁ = some y ∧ p.2 x₂ = some y
    let φ_a := projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => p.1 = a) φ
    have hde : projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ) =
        projOutcomes P (decompAll φ_a) := by
      ext ⟨a', D⟩
      rw [projOutcomes_apply, projOutcomes_apply]
      by_cases ha : a' = a
      · subst ha
        simp only [HitColl, P, eq_true hne, true_and, x₁, x₂]
        split_ifs
        · exact decompAll_eq_of_eq_on_adv (fun _ => by simp [φ_a]) D
        · rfl
      · have h0 : (decompAll φ_a).ofLp (a', D) = 0 := by
          simpa using decompAll_eq_of_eq_on_adv (ψ₁ := φ_a) (ψ₂ := 0) (a := a')
            (fun _ => by simp [φ_a, ha]) D
        simp only [ha, false_and, ↓reduceIte, h0, ite_self]
    have hnorm_eq : ‖projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ)‖ =
        ‖projOutcomes P (decompSlot x₂ (decompSlot x₁ φ_a))‖ := by
      rw [hde, decompAll_eq_decompRestTwo_comp hne,
        decompList_comm_projOutcomes (((univ : Finset ι).erase x₁).erase x₂).toList P
          (fun z hz _ _ _ => by
            rw [Finset.mem_toList] at hz
            simp only [P, Function.update_of_ne (mem_erase.mp (mem_erase.mp hz).2).1.symm,
              Function.update_of_ne (mem_erase.mp hz).1.symm]),
        LinearIsometryEquiv.norm_map]
    let ψ₁ := decompSlot x₁ φ_a
    let ψ₂ := decompSlot x₂ (projOutcomes (fun p => ¬ P p) ψ₁)
    have hstep1 : ‖projOutcomes P ψ₁‖ ≤ Real.sqrt (2 / (Fintype.card Y : ℝ)) * ‖φ_a‖ :=
      norm_proj_eq_some_decompSlot_le x₁ (fun p => p.2 x₂)
        (fun _ _ _ => Function.update_of_ne hne.symm _ _) φ_a fun a' D y h1 h2 => by
          simp only [φ_a, projOutcomes_apply, hgood a' D ⟨x₁, x₂, hne, y, h1, h2⟩, ite_self]
    have hstep2 : ‖projOutcomes P ψ₂‖ ≤ Real.sqrt (2 / (Fintype.card Y : ℝ)) * ‖φ_a‖ := by
      rw [show projOutcomes P ψ₂ =
          projOutcomes (fun p => ∃ y, p.2 x₂ = some y ∧ p.2 x₁ = some y) ψ₂ from by
            ext p; simp only [projOutcomes_apply, P, and_comm]]
      exact (norm_proj_eq_some_decompSlot_le x₂ (fun p => p.2 x₁)
        (fun _ _ _ => Function.update_of_ne hne _ _) _ fun _ _ y h1 h2 => by
          simp only [projOutcomes_apply, show P _ from ⟨y, h2, h1⟩, not_true_eq_false,
            ↓reduceIte]).trans (mul_le_mul_of_nonneg_left
          ((norm_projOutcomes_le _ ψ₁).trans_eq ((decompSlot x₁).norm_map _)) (Real.sqrt_nonneg _))
    have hsplit : projOutcomes P (decompSlot x₂ ψ₁) =
        projOutcomes P (decompSlot x₂ (projOutcomes P ψ₁)) + projOutcomes P ψ₂ := by
      conv_lhs => rw [← projOutcomes_add_projOutcomes_not P ψ₁, map_add, map_add]
    have ht1 := ((norm_projOutcomes_le P (decompSlot x₂ (projOutcomes P ψ₁))).trans_eq
      ((decompSlot x₂).norm_map _)).trans hstep1
    rw [hnorm_eq, hsplit]
    linarith [norm_add_le (projOutcomes P (decompSlot x₂ (projOutcomes P ψ₁))) (projOutcomes P ψ₂)]
  · have hzero : projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ) = 0 := by
      ext ⟨a', D⟩
      rw [projOutcomes_apply, WithLp.ofLp_zero, Pi.zero_apply, ite_eq_right_iff]
      rintro ⟨rfl, h12, _⟩
      exact absurd h12 hne
    rw [hzero, norm_zero]
    positivity

open Classical in
private theorem norm_hitColl_decompAll_good_le
    (outX₁ outX₂ : ι × Y × W → ι) (φ : JointState ι Y W)
    (hgood : ∀ a D, BadColl D → φ.ofLp (a, D) = 0) :
    ‖projOutcomes (HitColl outX₁ outX₂) (decompAll φ)‖ ≤
      Real.sqrt (8 / (Fintype.card Y : ℝ)) * ‖φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_projOutcomes_sq, measureProb, sum_filter,
    Fintype.sum_prod_type]
  calc
    ∑ a : ι × Y × W, ∑ D : OracleDB ι Y,
        (if HitColl outX₁ outX₂ (a, D) then ‖(decompAll φ).ofLp (a, D)‖ ^ 2 else 0)
        = ∑ a : ι × Y × W,
            ‖projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ)‖ ^ 2 :=
      sum_congr rfl fun a _ => by
        rw [norm_projOutcomes_sq, measureProb, sum_filter, Fintype.sum_prod_type, sum_eq_single a
          (fun a' _ ha' => sum_eq_zero fun D _ => by simp only [ha', false_and, ↓reduceIte])
          (fun h' => absurd (mem_univ a) h')]
        simp only [true_and]
    _ ≤ ∑ a : ι × Y × W, (8 / (Fintype.card Y : ℝ)) *
          ‖projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => p.1 = a) φ‖ ^ 2 :=
      sum_le_sum fun a _ => by
        calc _ ≤ (2 * Real.sqrt (2 / (Fintype.card Y : ℝ)) *
              ‖projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => p.1 = a) φ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_hitColl_slice_le outX₁ outX₂ φ hgood a) 2
          _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    _ = (8 / (Fintype.card Y : ℝ)) * ‖φ‖ ^ 2 := by
      rw [← mul_sum, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type (f := fun p : (ι × Y × W) × OracleDB ι Y => ‖φ.ofLp p‖ ^ 2)]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [norm_projOutcomes_sq, measureProb, sum_filter, Fintype.sum_prod_type, sum_eq_single a
        (fun _ _ ha' => sum_eq_zero fun _ _ => by simp only [ha', ↓reduceIte])
        (fun h => absurd (mem_univ a) h)]
      simp only [↓reduceIte]

/-- **QROM Collision-Resistance Bound**: for any `QromRange Y`, `q`-query algorithm `A`
(`‖A.init‖ ≤ 1`), and pair of index readouts `outX₁, outX₂`, the expected collision probability
`Pr[outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a)]` is at most `6 * (q * √q + 2)² / |Y|`.

Unverified-locator compressed-oracle bound after [Zhandry2019] (asymptotically matching the
`O(|Y|^{1/3})` quantum collision-finding algorithm of [BHT1998]; explicit constant differs from
Zhandry's constant; no `register_result` entry pending source check). -/
theorem qrom_collision_bound
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX₁ outX₂ : ι × Y × W → ι) (q : ℕ) :
    (𝔼 H : ι → Y,
      measureProb (A.runAt addStep H q)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) ≤
      6 * ((q : ℝ) * Real.sqrt (q : ℝ) + 2) ^ 2 / (Fintype.card Y : ℝ) := by
  classical
  have hbad : ‖projDB BadColl (compJointRun A q)‖ ≤
      ((q : ℝ) * Real.sqrt (6 * (q : ℝ) / (Fintype.card Y : ℝ))) * ‖A.init‖ := by
    have hb := norm_projDB_compJointRun_le R BadColl
      (by rintro ⟨_, _, _, _, h, _⟩; cases h) (fun t => (t : ℝ)) badColl_stable A q
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc
      ∑ t ∈ range q, Real.sqrt (6 * (t : ℝ) / (Fintype.card Y : ℝ))
          ≤ ∑ _t ∈ range q, Real.sqrt (6 * (q : ℝ) / (Fintype.card Y : ℝ)) :=
        sum_le_sum fun t ht => Real.sqrt_le_sqrt <| by
          have hle : (t : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_range.mp ht).le
          gcongr
      _ = (q : ℝ) * Real.sqrt (6 * (q : ℝ) / (Fintype.card Y : ℝ)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
  have hres := qrom_bad_good_split_bound A hinit q
    (fun a H => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a)) BadColl (HitColl outX₁ outX₂)
    (fun a H ⟨hne, heq⟩ => ⟨hne, H (outX₁ a), rfl, congrArg Option.some heq.symm⟩)
    (Real.sqrt_nonneg _) hbad (norm_hitColl_decompAll_good_le outX₁ outX₂)
  have h8_le_24 : Real.sqrt (8 / (Fintype.card Y : ℝ)) ≤
      2 * Real.sqrt (6 / (Fintype.card Y : ℝ)) := by
    rw [show (2 : ℝ) = Real.sqrt 4 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by rw [← mul_div_assoc]; gcongr; norm_num)
  have hq_eq : Real.sqrt (6 * (q : ℝ) / (Fintype.card Y : ℝ)) =
      Real.sqrt (q : ℝ) * Real.sqrt (6 / (Fintype.card Y : ℝ)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
    congr 1
    ring
  refine hres.trans <|
    (pow_le_pow_left₀ (add_nonneg (mul_nonneg (Nat.cast_nonneg q) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (add_le_add (le_refl _) h8_le_24) 2).trans_eq ?_
  rw [hq_eq, ← mul_assoc, ← add_mul, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Cubic form of the QROM collision-resistance bound:
`(𝔼 H, Pr[outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a)]) ≤ (12 * q³ + 48) / |Y|`. -/
theorem qrom_collision_bound_cubic
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX₁ outX₂ : ι × Y × W → ι) (q : ℕ) :
    (𝔼 H : ι → Y,
      measureProb (A.runAt addStep H q)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) ≤
      (12 * (q : ℝ) ^ 3 + 48) / (Fintype.card Y : ℝ) := by
  refine (qrom_collision_bound R A hinit outX₁ outX₂ q).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h2 : ((q : ℝ) * Real.sqrt (q : ℝ) + 2) ^ 2 ≤
      2 * (((q : ℝ) * Real.sqrt (q : ℝ)) ^ 2 + 2 ^ 2) := by
    nlinarith [sq_nonneg ((q : ℝ) * Real.sqrt (q : ℝ) - 2)]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)] at h2
  nlinarith

end Collision

end Cslib.Crypto.QROM
