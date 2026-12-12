/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QROM Multi-Target Preimage, Zero-Finding, and BHT Collision-Resistance Bounds

This module derives concrete multi-target preimage, zero-finding, and BHT collision-resistance
bounds in the Quantum Random Oracle Model (QROM) from Zhandry's compressed standard oracle
(`CslibFrontier.Crypto.Quantum.QROM.CompressedOracle`) ([Zhandry2019]; [BHT1998]):

1. **Multi-target preimage and zero-finding (`qrom_preimage_bound`, `qrom_preimage_bound_quad`,
   `qrom_zero_finding_bound`, `qrom_preimage_bitString_bound` and `A.run` wrappers)**: any
   `q`-query quantum algorithm (`‖A.init‖ ≤ 1`) finds an input mapping into a target set `T` with
   probability at most `(q * √(6 * |T|) + √(2 * |T|))² / |Y| ≤ (12 * q² + 4) * |T| / |Y|`.
2. **BHT collision resistance (`qrom_collision_bound`, `qrom_collision_bound_cubic`,
   `qrom_collision_bound_pos`, `qrom_collision_bitString_bound` and `A.run` wrappers)**: any
   `q`-query quantum algorithm (`‖A.init‖ ≤ 1`) finds distinct colliding inputs `x₁ ≠ x₂` with
   `H x₁ = H x₂` with probability at most `6 * (q * √q + 2)² / |Y| ≤ (12 * q³ + 48) / |Y|`
   (and `≤ 54 * q³ / |Y|` for `1 ≤ q`), matching the `O(q³ / |Y|)` BHT barrier [BHT1998].

## Main results

* `Cslib.Crypto.QROM.qrom_preimage_bound`, `Cslib.Crypto.QROM.qrom_preimage_bound_quad`,
  `Cslib.Crypto.QROM.qrom_zero_finding_bound`, `Cslib.Crypto.QROM.qrom_preimage_bitString_bound`,
  `Cslib.Crypto.QROM.qrom_preimage_run_bound`, `Cslib.Crypto.QROM.qrom_zero_finding_run_bound`,
  `Cslib.Crypto.QROM.qrom_preimage_bitString_run_bound`.
* `Cslib.Crypto.QROM.qrom_collision_bound`, `Cslib.Crypto.QROM.qrom_collision_bound_cubic`,
  `Cslib.Crypto.QROM.qrom_collision_bound_pos`, `Cslib.Crypto.QROM.qrom_collision_bitString_bound`,
  `Cslib.Crypto.QROM.qrom_collision_run_bound`, `Cslib.Crypto.QROM.qrom_collision_cubic_run_bound`,
  `Cslib.Crypto.QROM.qrom_collision_bitString_run_bound`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [G. Brassard, P. Høyer, A. Tapp, *Quantum Cryptanalysis of Hash and Claw-Free
  Functions*][BHT1998], LATIN 1998, LNCS 1380, pp. 163–169 (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString
open scoped BigOperators

/-! ### Shared Compressed-Oracle Reduction Helpers -/

section Helpers

private theorem norm_projOutcomes_le' {κ : Type*} [Fintype κ]
    (P : κ → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ κ) :
    ‖projOutcomes P ψ‖ ≤ ‖ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_projOutcomes_sq, ← measureProb_univ]
  exact measureProb_le_measureProb_univ ψ _

private theorem inner_ket_eq_ofLp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : κ) (v : EuclideanSpace ℂ κ) :
    inner ℂ (ket x) v = v.ofLp x := by
  rw [PiLp.inner_apply, sum_eq_single x
    (fun d _ hd => by simp only [ket_apply, hd, ↓reduceIte, inner_zero_left])
    (fun h' => absurd (mem_univ x) h')]
  simp only [ket_apply, ↓reduceIte, RCLike.inner_apply', map_one, one_mul]

private theorem inner_projOutcomes_self_eq_norm_sq {κ : Type*} [Fintype κ]
    (P : κ → Prop) [DecidablePred P] (v : EuclideanSpace ℂ κ) :
    inner ℂ (projOutcomes P v) v = ((‖projOutcomes P v‖ ^ 2 : ℝ) : ℂ) := by
  have horth : inner ℂ (projOutcomes P v) (projOutcomes (fun x => ¬ P x) v) = 0 :=
    inner_projOutcomes_eq_zero P (fun x => ¬ P x) (fun _ h => h.2 h.1) v v
  conv_lhs => arg 3; rw [← projOutcomes_add_projOutcomes_not P v]
  rw [inner_add_right, horth, add_zero, inner_self_eq_norm_sq_to_K, ← map_pow]
  rfl

private theorem inner_decompAll {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [Nonempty Y]
    (u v : JointState ι Y W) :
    inner ℂ u (decompAll v) = inner ℂ (decompAll u) v := by
  simpa only [decompAll_involutive] using
    (decompAll (ι := ι) (Y := Y) (W := W)).inner_map_map (decompAll u) v

private theorem decompList_comm_projOutcomes {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [Nonempty Y]
    (l : List ι) (P : (ι × Y × W) × OracleDB ι Y → Prop) [DecidablePred P]
    (hinv : ∀ z ∈ l, ∀ a D d, P (a, Function.update D z d) ↔ P (a, D))
    (ψ : JointState ι Y W) :
    projOutcomes P (decompList l ψ) = decompList l (projOutcomes P ψ) := by
  have hslot (z : ι) (hz : ∀ a D d, P (a, Function.update D z d) ↔ P (a, D))
      (φ : JointState ι Y W) :
      projOutcomes P (decompSlot z φ) = decompSlot z (projOutcomes P φ) := by
    ext ⟨a, D⟩
    rw [projOutcomes_apply, decompSlot_apply, decompSlot_apply]
    by_cases hP : P (a, D)
    · simp only [hP, ↓reduceIte]
      refine congrArg (fun v => (localDecomp Y v).ofLp (D z)) ?_
      ext d
      simp only [projOutcomes_apply, (hz a D d).mpr hP, ↓reduceIte]
    · simp only [hP, ↓reduceIte]
      have hzero : (WithLp.toLp 2 fun d : Option Y =>
          (projOutcomes P φ).ofLp (a, Function.update D z d)) = 0 := by
        ext d
        have hd : ¬ P (a, Function.update D z d) := fun h => hP ((hz a D d).mp h)
        simp only [projOutcomes_apply, hd, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
      rw [hzero, map_zero]
      rfl
  induction l generalizing ψ with
  | nil => rw [decompList_nil, decompList_nil]
  | cons z zs ih =>
    simp only [decompList_cons]
    rw [ih (fun w hw => hinv w (List.mem_cons_of_mem z hw)),
      hslot z (hinv z (List.mem_cons_self ..))]

private theorem measureProb_event_le_projOutcomes {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) (q : ℕ)
    (E : (ι × Y × W) → (ι → Y) → Prop) [∀ H, DecidablePred fun a => E a H]
    (Hit : (ι × Y × W) × OracleDB ι Y → Prop) [DecidablePred Hit]
    (himp : ∀ a H, E a H → Hit (a, Option.some ∘ H)) :
    (𝔼 H : ι → Y, measureProb (A.runAt addStep H q) (univ.filter fun a => E a H)) ≤
      ‖projOutcomes Hit (decompAll (compJointRun A q))‖ ^ 2 := by
  have hcl := measureProb_stdJointRun_eq_expect A q E
  have hfilt :
      (𝔼 H : ι → Y, measureProb (A.runAt addStep H q) (univ.filter fun a => E a H)) =
        𝔼 H : ι → Y, measureProb (A.runAt addStep H q)
          (@Finset.filter _ (fun a => E a H) (fun _ => Classical.propDecidable _) univ) :=
    expect_congr rfl fun H _ => congrArg (measureProb _) (by
      ext a; simp only [mem_filter, mem_univ, true_and])
  rw [hfilt, ← hcl, ← stdJointRun_eq_decompAll_compJointRun, norm_projOutcomes_sq]
  refine measureProb_mono _ fun ⟨a, D⟩ hp => ?_
  simp only [mem_filter] at hp
  obtain ⟨H, hD, hE⟩ := hp.2
  subst hD
  exact mem_filter.mpr ⟨mem_univ _, himp a H hE⟩

private theorem qrom_bad_good_split_bound {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1) (q : ℕ)
    (E : (ι × Y × W) → (ι → Y) → Prop) [∀ H, DecidablePred fun a => E a H]
    (Bad : OracleDB ι Y → Prop) [DecidablePred Bad]
    (Hit : (ι × Y × W) × OracleDB ι Y → Prop) [DecidablePred Hit]
    (himp : ∀ a H, E a H → Hit (a, Option.some ∘ H))
    {cBad cGood : ℝ} (hcBad : 0 ≤ cBad) (hcGood : 0 ≤ cGood)
    (hbad : ‖projDB Bad (compJointRun A q)‖ ≤ cBad * ‖A.init‖)
    (hgood : ∀ φ : JointState ι Y W,
      (∀ a D, Bad D → φ.ofLp (a, D) = 0) → ‖projOutcomes Hit (decompAll φ)‖ ≤ cGood * ‖φ‖) :
    (𝔼 H : ι → Y, measureProb (A.runAt addStep H q) (univ.filter fun a => E a H)) ≤
      (cBad + cGood) ^ 2 := by
  let φ := compJointRun A q
  let ψ_bad := projDB Bad φ
  let ψ_good := projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => ¬ Bad p.2) φ
  have h1 : ‖projOutcomes Hit (decompAll ψ_bad)‖ ≤ cBad := by
    have hnorm := (norm_projOutcomes_le' Hit (decompAll ψ_bad)).trans_eq (decompAll.norm_map _)
    exact (hnorm.trans hbad).trans (mul_le_of_le_one_right hcBad hinit)
  have h2 : ‖projOutcomes Hit (decompAll ψ_good)‖ ≤ cGood := by
    have hg := hgood ψ_good fun a D hD => by
      simp only [ψ_good, projOutcomes_apply, hD, not_true_eq_false, ↓reduceIte]
    have hng : ‖ψ_good‖ ≤ 1 :=
      (norm_projOutcomes_le' _ φ).trans ((norm_compJointRun A q).le.trans hinit)
    exact hg.trans (mul_le_of_le_one_right hcGood hng)
  have htri : ‖projOutcomes Hit (decompAll φ)‖ ≤ cBad + cGood := by
    have hde : projOutcomes Hit (decompAll φ) =
        projOutcomes Hit (decompAll ψ_bad) + projOutcomes Hit (decompAll ψ_good) := by
      conv_lhs =>
        rw [← projOutcomes_add_projOutcomes_not (fun p : (ι × Y × W) × OracleDB ι Y => Bad p.2) φ,
          map_add, map_add]
      rfl
    rw [hde]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact (measureProb_event_le_projOutcomes A q E Hit himp).trans
    (pow_le_pow_left₀ (norm_nonneg _) htri 2)

end Helpers

/-! ### QROM Multi-Target Preimage and Zero-Finding Bounds -/

section Preimage

private def BadPreimage {ι Y : Type*} (T : Finset Y) (D : OracleDB ι Y) : Prop :=
  ∃ x : ι, ∃ y ∈ T, D x = some y

private def HitPreimage {ι Y W : Type*} (T : Finset Y) (outX : ι × Y × W → ι)
    (p : (ι × Y × W) × OracleDB ι Y) : Prop :=
  ∃ y ∈ T, p.2 (outX p.1) = some y

private theorem badPreimage_stable {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset Y) (t : ℕ) (x : ι) (D : OracleDB ι Y) (_ : (dbSupport D).card ≤ t) :
    ∃ F : Finset Y, (F.card : ℝ) ≤ (T.card : ℝ) ∧
      ((∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ BadPreimage T (Function.update D x d)) ∨
       (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → BadPreimage T (Function.update D x d))) := by
  by_cases hex : ∃ j : ι, j ≠ x ∧ ∃ y ∈ T, D j = some y
  · refine ⟨T, le_rfl, Or.inr fun d _ => ?_⟩
    obtain ⟨j, hjx, y, hyT, hDj⟩ := hex
    exact ⟨j, y, hyT, by rw [Function.update_of_ne hjx, hDj]⟩
  · refine ⟨T, le_rfl, Or.inl fun d hd ⟨j, y, hyT, hupd⟩ => ?_⟩
    by_cases hjx : j = x
    · subst hjx
      rw [Function.update_self] at hupd
      exact hd y hyT hupd
    · rw [Function.update_of_ne hjx] at hupd
      exact hex ⟨j, hjx, y, hyT, hupd⟩

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
  [Fintype W] [AddCommGroup Y]

private theorem norm_hitPreimage_single_le
    (T : Finset Y) (outX : ι × Y × W → ι) (φ : JointState ι Y W)
    (hgood : ∀ a D, BadPreimage T D → φ.ofLp (a, D) = 0) {y : Y} (hy : y ∈ T) :
    ‖projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => p.2 (outX p.1) = some y)
        (decompAll φ)‖ ^ 2 ≤
      (2 / (Fintype.card Y : ℝ)) * ‖φ‖ ^ 2 := by
  let P : (ι × Y × W) × OracleDB ι Y → Prop := fun p => p.2 (outX p.1) = some y
  let ξ := projOutcomes P (decompAll φ)
  have hzero_on : inner ℂ (projOutcomes P (decompAll ξ)) φ = 0 := by
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun ⟨a, D⟩ _ => ?_
    by_cases hD : D (outX a) = some y
    · simp only [hgood a D ⟨outX a, y, hy, hD⟩, inner_zero_right]
    · simp only [projOutcomes_apply, P, hD, ↓reduceIte, inner_zero_left]
  have hinner_eq : ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (projOutcomes (fun p => ¬ P p) (decompAll ξ)) φ := by
    conv_lhs =>
      rw [← inner_projOutcomes_self_eq_norm_sq, inner_decompAll,
        ← projOutcomes_add_projOutcomes_not P (decompAll ξ), inner_add_left, hzero_on, zero_add]
  have hrec := norm_mismatch_decompAll_le outX (fun _ => y) ξ fun a D hne => by
    simp only [ξ, projOutcomes_apply, P, hne, ↓reduceIte]
  have hle : ‖ξ‖ ^ 2 ≤ (Real.sqrt (2 / (Fintype.card Y : ℝ)) * ‖φ‖) * ‖ξ‖ := by
    have hnorm_eq : ‖ξ‖ ^ 2 = ‖inner ℂ (projOutcomes (fun p => ¬ P p) (decompAll ξ)) φ‖ := by
      rw [← hinner_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (projOutcomes (fun p => ¬ P p) (decompAll ξ)) φ
    have hmul := mul_le_mul_of_nonneg_right hrec (norm_nonneg φ)
    linarith
  have hsq : ‖ξ‖ ^ 2 ≤ (Real.sqrt (2 / (Fintype.card Y : ℝ)) * ‖φ‖) ^ 2 := by
    nlinarith [sq_nonneg (‖ξ‖ - Real.sqrt (2 / (Fintype.card Y : ℝ)) * ‖φ‖)]
  rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq

open Classical in
private theorem norm_hitPreimage_decompAll_good_le
    (T : Finset Y) (outX : ι × Y × W → ι) (φ : JointState ι Y W)
    (hgood : ∀ a D, BadPreimage T D → φ.ofLp (a, D) = 0) :
    ‖projOutcomes (HitPreimage T outX) (decompAll φ)‖ ≤
      Real.sqrt (2 * (T.card : ℝ) / (Fintype.card Y : ℝ)) * ‖φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_projOutcomes_sq, measureProb, sum_filter]
  have hpt (p : (ι × Y × W) × OracleDB ι Y) :
      (if HitPreimage T outX p then ‖(decompAll φ).ofLp p‖ ^ 2 else 0) =
        ∑ y ∈ T, if p.2 (outX p.1) = some y then ‖(decompAll φ).ofLp p‖ ^ 2 else 0 := by
    by_cases hhit : HitPreimage T outX p
    · obtain ⟨y₀, hy₀, hp0⟩ := hhit
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨y₀, hy₀, hp0⟩ h, sum_eq_single y₀ (fun y _ hy =>
          ite_eq_right_iff.mpr fun h => absurd (Option.some.inj (h.symm.trans hp0)) hy)
        (fun h' => absurd hy₀ h'), ite_eq_left_iff.mpr fun h => absurd hp0 h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hhit]
      exact (sum_eq_zero fun y hy => ite_eq_right_iff.mpr fun h => absurd ⟨y, hy, h⟩ hhit).symm
  simp_rw [hpt]
  rw [sum_comm]
  calc
    ∑ y ∈ T, ∑ p : (ι × Y × W) × OracleDB ι Y,
        (if p.2 (outX p.1) = some y then ‖(decompAll φ).ofLp p‖ ^ 2 else 0)
        ≤ ∑ _y ∈ T, (2 / (Fintype.card Y : ℝ)) * ‖φ‖ ^ 2 := sum_le_sum fun y hy => by
      simpa only [norm_projOutcomes_sq, measureProb, sum_filter] using
        norm_hitPreimage_single_le T outX φ hgood hy
    _ = (2 * (T.card : ℝ) / (Fintype.card Y : ℝ)) * ‖φ‖ ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      ring

/-- **QROM Multi-Target Preimage Bound**: for any `QromRange Y`, `q`-query algorithm `A`
(`‖A.init‖ ≤ 1`), output readout `outX`, and target set `T : Finset Y`, the expected success
probability of finding an input `x` with `H x ∈ T` is at most
`(q * √(6 * |T|) + √(2 * |T|))² / |Y|`. -/
theorem qrom_preimage_bound
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × Y × W → ι) (T : Finset Y) (q : ℕ) :
    (𝔼 H : ι → Y,
      measureProb (A.runAt addStep H q) (univ.filter fun a => H (outX a) ∈ T)) ≤
      ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ)) + Real.sqrt (2 * (T.card : ℝ))) ^ 2 /
        (Fintype.card Y : ℝ) := by
  classical
  have hbad : ‖projDB (BadPreimage T) (compJointRun A q)‖ ≤
      ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ) / (Fintype.card Y : ℝ))) * ‖A.init‖ := by
    have hb := norm_projDB_compJointRun_le R (BadPreimage T)
      (by rintro ⟨_, _, _, h⟩; cases h) (fun _ => (T.card : ℝ)) (badPreimage_stable T) A q
    simpa only [sum_const, card_range, nsmul_eq_mul] using hb
  have hres := qrom_bad_good_split_bound A hinit q (fun a H => H (outX a) ∈ T) (BadPreimage T)
    (HitPreimage T outX) (fun a H hH => ⟨H (outX a), hH, rfl⟩)
    (by positivity) (Real.sqrt_nonneg _) hbad (norm_hitPreimage_decompAll_good_le T outX)
  refine hres.trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), mul_div_assoc', ← add_div,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Quadratic form of the QROM multi-target preimage bound:
`(𝔼 H, Pr[H (outX a) ∈ T]) ≤ (12 * q² + 4) * |T| / |Y|`. -/
theorem qrom_preimage_bound_quad
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × Y × W → ι) (T : Finset Y) (q : ℕ) :
    (𝔼 H : ι → Y,
      measureProb (A.runAt addStep H q) (univ.filter fun a => H (outX a) ∈ T)) ≤
      (12 * (q : ℝ) ^ 2 + 4) * (T.card : ℝ) / (Fintype.card Y : ℝ) := by
  refine (qrom_preimage_bound R A hinit outX T q).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h2 : ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ)) + Real.sqrt (2 * (T.card : ℝ))) ^ 2 ≤
      2 * (((q : ℝ) * Real.sqrt (6 * (T.card : ℝ))) ^ 2 + Real.sqrt (2 * (T.card : ℝ)) ^ 2) := by
    nlinarith [sq_nonneg ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ)) - Real.sqrt (2 * (T.card : ℝ)))]
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
  linarith

/-- **QROM Zero-Finding Bound**: specializing `qrom_preimage_bound` to `T = {0}`,
`(𝔼 H, Pr[H (outX a) = 0]) ≤ (q * √6 + √2)² / |Y|`. -/
theorem qrom_zero_finding_bound
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × Y × W → ι) (q : ℕ) :
    (𝔼 H : ι → Y,
      measureProb (A.runAt addStep H q) (univ.filter fun a => H (outX a) = 0)) ≤
      ((q : ℝ) * Real.sqrt 6 + Real.sqrt 2) ^ 2 / (Fintype.card Y : ℝ) := by
  simpa only [mem_singleton, card_singleton, Nat.cast_one, mul_one] using
    qrom_preimage_bound R A hinit outX ({0} : Finset Y) q

/-- **BitString Multi-Target Preimage Bound**: specialization of `qrom_preimage_bound` to
`Y = BitString lam` using `bitStringQromRange lam`. -/
theorem qrom_preimage_bitString_bound
    {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (lam : ℕ) (A : QuantumOracleAlg ι (BitString lam) W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × BitString lam × W → ι) (T : Finset (BitString lam)) (q : ℕ) :
    (𝔼 H : ι → BitString lam,
      measureProb (A.runAt addStep H q) (univ.filter fun a => H (outX a) ∈ T)) ≤
      ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ)) + Real.sqrt (2 * (T.card : ℝ))) ^ 2 /
        (2 : ℝ) ^ lam := by
  have h := qrom_preimage_bound (bitStringQromRange lam) A hinit outX T q
  rwa [show (Fintype.card (BitString lam) : ℝ) = (2 : ℝ) ^ lam by
    rw [Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat]] at h

/-- **QROM Multi-Target Preimage Bound (`A.run` form)**: for any `QromRange Y` and algorithm `A`
with `‖A.init‖ ≤ 1` and `A.queries ≤ q`, the expected probability that `A.run addStep H` finds an
input mapping into `T` is at most `(q * √(6 * |T|) + √(2 * |T|))² / |Y|`. -/
theorem qrom_preimage_run_bound
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × Y × W → ι) (T : Finset Y) (q : ℕ) (hq : A.queries ≤ q) :
    (𝔼 H : ι → Y,
      measureProb (A.run addStep H) (univ.filter fun a => H (outX a) ∈ T)) ≤
      ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ)) + Real.sqrt (2 * (T.card : ℝ))) ^ 2 /
        (Fintype.card Y : ℝ) := by
  have hqr : (A.queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  refine (qrom_preimage_bound R A hinit outX T A.queries).trans ?_
  gcongr

/-- **QROM Zero-Finding Bound (`A.run` form)**: for any `QromRange Y` and algorithm `A` with
`‖A.init‖ ≤ 1` and `A.queries ≤ q`, `(𝔼 H, Pr[H (outX a) = 0]) ≤ (q * √6 + √2)² / |Y|`. -/
theorem qrom_zero_finding_run_bound
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × Y × W → ι) (q : ℕ) (hq : A.queries ≤ q) :
    (𝔼 H : ι → Y,
      measureProb (A.run addStep H) (univ.filter fun a => H (outX a) = 0)) ≤
      ((q : ℝ) * Real.sqrt 6 + Real.sqrt 2) ^ 2 / (Fintype.card Y : ℝ) := by
  have hqr : (A.queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  refine (qrom_zero_finding_bound R A hinit outX A.queries).trans ?_
  gcongr

/-- **BitString Multi-Target Preimage Bound (`A.run` form)**: specialization of
`qrom_preimage_run_bound` to `Y = BitString lam` for any algorithm `A` with `A.queries ≤ q`. -/
theorem qrom_preimage_bitString_run_bound
    {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (lam : ℕ) (A : QuantumOracleAlg ι (BitString lam) W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × BitString lam × W → ι) (T : Finset (BitString lam))
    (q : ℕ) (hq : A.queries ≤ q) :
    (𝔼 H : ι → BitString lam,
      measureProb (A.run addStep H) (univ.filter fun a => H (outX a) ∈ T)) ≤
      ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ)) + Real.sqrt (2 * (T.card : ℝ))) ^ 2 /
        (2 : ℝ) ^ lam := by
  have hqr : (A.queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  refine (qrom_preimage_bitString_bound lam A hinit outX T A.queries).trans ?_
  gcongr

end Preimage

/-! ### Zhandry's BHT QROM Collision-Resistance Bounds -/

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

private noncomputable def toD2 {ι Y : Type*} [DecidableEq ι] (x₁ x₂ : ι)
    (Drest : {j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y) (d₁ d₂ : Option Y) : OracleDB ι Y :=
  fun j => if h₁ : j = x₁ then d₁ else if h₂ : j = x₂ then d₂ else Drest ⟨j, h₁, h₂⟩

private noncomputable def slotTwoEquiv {ι Y : Type*} [DecidableEq ι] {x₁ x₂ : ι} (h12 : x₁ ≠ x₂) :
    OracleDB ι Y ≃ ({j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y) × (Option Y × Option Y) where
  toFun D := (fun j => D j.val, (D x₁, D x₂))
  invFun q := toD2 x₁ x₂ q.1 q.2.1 q.2.2
  left_inv D := by
    funext j
    by_cases h₁ : j = x₁
    · subst h₁
      simp only [toD2, ↓reduceDIte]
    · by_cases h₂ : j = x₂
      · subst h₂
        simp only [toD2, h₁, ↓reduceDIte]
      · simp only [toD2, h₁, h₂, ↓reduceDIte]
  right_inv := by
    rintro ⟨Drest, d₁, d₂⟩
    refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ ?_)
    · obtain ⟨h1, h2⟩ := j.property
      simp only [toD2, h1, h2, ↓reduceDIte]
    · simp only [toD2, ↓reduceDIte]
    · simp only [toD2, h12.symm, ↓reduceDIte]

private theorem toD2_update_left {ι Y : Type*} [DecidableEq ι] {x₁ x₂ : ι}
    (Drest : {j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y) (d₁ d₂ d₁' : Option Y) :
    Function.update (toD2 x₁ x₂ Drest d₁ d₂) x₁ d₁' = toD2 x₁ x₂ Drest d₁' d₂ := by
  funext j
  by_cases h₁ : j = x₁
  · subst h₁
    simp only [Function.update_self, toD2, ↓reduceDIte]
  · by_cases h₂ : j = x₂
    · subst h₂
      simp only [Function.update_of_ne h₁, toD2, h₁, ↓reduceDIte]
    · simp only [Function.update_of_ne h₁, toD2, h₁, h₂, ↓reduceDIte]

private theorem toD2_update_right {ι Y : Type*} [DecidableEq ι] {x₁ x₂ : ι} (h12 : x₁ ≠ x₂)
    (Drest : {j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y) (d₁ d₂ d₂' : Option Y) :
    Function.update (toD2 x₁ x₂ Drest d₁ d₂) x₂ d₂' = toD2 x₁ x₂ Drest d₁ d₂' := by
  funext j
  by_cases h₁ : j = x₁
  · subst h₁
    simp only [Function.update_of_ne h12, toD2, ↓reduceDIte]
  · by_cases h₂ : j = x₂
    · subst h₂
      simp only [Function.update_self, toD2, h₁, ↓reduceDIte]
    · simp only [Function.update_of_ne h₂, toD2, h₁, h₂, ↓reduceDIte]

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
  [Fintype W] [AddCommGroup Y]

private theorem norm_sq_decompDiff (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    ‖decompDiff Y‖ ^ 2 = 2 := by
  have h := congrArg RCLike.re (inner_decompDiff_self Y)
  rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re, RCLike.re_to_complex] at h
  norm_num at h
  exact h

private noncomputable def decompDiffTwo (Y : Type*) [Fintype Y] [DecidableEq Y] :
    EuclideanSpace ℂ (Option Y × Option Y) :=
  WithLp.toLp 2 fun p => (decompDiff Y).ofLp p.1 * (decompDiff Y).ofLp p.2

private theorem norm_sq_decompDiffTwo (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    ‖decompDiffTwo Y‖ ^ 2 = 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hfactor :
      (∑ d₁ : Option Y, ∑ d₂ : Option Y, ‖(decompDiffTwo Y).ofLp (d₁, d₂)‖ ^ 2) =
        (∑ d₁ : Option Y, ‖(decompDiff Y).ofLp d₁‖ ^ 2) *
          (∑ d₂ : Option Y, ‖(decompDiff Y).ofLp d₂‖ ^ 2) := by
    rw [sum_mul_sum]
    refine sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => ?_
    change ‖(decompDiff Y).ofLp d₁ * (decompDiff Y).ofLp d₂‖ ^ 2 = _
    rw [norm_mul, mul_pow]
  rw [hfactor, ← EuclideanSpace.norm_sq_eq, norm_sq_decompDiff Y]
  norm_num

private theorem localDecomp_apply_some_eq (v : EuclideanSpace ℂ (Option Y)) (y : Y) :
    (localDecomp Y v).ofLp (some y) =
      v.ofLp (some y) +
        (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) * inner ℂ (decompDiff Y) v := by
  rw [← inner_ket_eq_ofLp, inner_localDecomp, localDecomp_ket_some, inner_add_left,
    inner_smul_left, inner_ket_eq_ofLp, Complex.conj_ofReal]

private theorem decompSlotTwo_apply_some_some
    {x₁ x₂ : ι} (h12 : x₁ ≠ x₂) (Drest : {j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y)
    (a : ι × Y × W) (φ : JointState ι Y W)
    (hdiag : ∀ y : Y, φ.ofLp (a, toD2 x₁ x₂ Drest (some y) (some y)) = 0) (y : Y) :
    let M : EuclideanSpace ℂ (Option Y × Option Y) :=
      WithLp.toLp 2 fun p => φ.ofLp (a, toD2 x₁ x₂ Drest p.1 p.2)
    let Mcol : EuclideanSpace ℂ (Option Y) := WithLp.toLp 2 fun d₁ => M.ofLp (d₁, some y)
    let Mrow : EuclideanSpace ℂ (Option Y) := WithLp.toLp 2 fun d₂ => M.ofLp (some y, d₂)
    let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
    (decompSlot x₂ (decompSlot x₁ φ)).ofLp (a, toD2 x₁ x₂ Drest (some y) (some y)) =
      c * inner ℂ (decompDiff Y) Mcol + c * inner ℂ (decompDiff Y) Mrow +
        (c * c) * inner ℂ (decompDiffTwo Y) M := by
  intro M Mcol Mrow c
  let colVec (d₂ : Option Y) : EuclideanSpace ℂ (Option Y) :=
    WithLp.toLp 2 fun d₁ => M.ofLp (d₁, d₂)
  let vouter : EuclideanSpace ℂ (Option Y) :=
    WithLp.toLp 2 fun d₂ => (localDecomp Y (colVec d₂)).ofLp (some y)
  have hslot2 :
      (decompSlot x₂ (decompSlot x₁ φ)).ofLp (a, toD2 x₁ x₂ Drest (some y) (some y)) =
        (localDecomp Y vouter).ofLp (some y) := by
    rw [decompSlot_apply, show toD2 x₁ x₂ Drest (some y) (some y) x₂ = some y by
      simp only [toD2, h12.symm, ↓reduceDIte]]
    refine congrArg (fun v => (localDecomp Y v).ofLp (some y)) ?_
    ext d₂
    change (decompSlot x₁ φ).ofLp (a, Function.update (toD2 x₁ x₂ Drest (some y) (some y)) x₂ d₂) =
      (localDecomp Y (colVec d₂)).ofLp (some y)
    rw [toD2_update_right h12, decompSlot_apply, show toD2 x₁ x₂ Drest (some y) d₂ x₁ = some y by
      simp only [toD2, ↓reduceDIte]]
    refine congrArg (fun v => (localDecomp Y v).ofLp (some y)) ?_
    ext d₁
    change φ.ofLp (a, Function.update (toD2 x₁ x₂ Drest (some y) d₂) x₁ d₁) = _
    rw [toD2_update_left]
  have hv0 : vouter.ofLp (some y) = c * inner ℂ (decompDiff Y) Mcol := by
    change (localDecomp Y (colVec (some y))).ofLp (some y) = _
    rw [localDecomp_apply_some_eq]
    change (colVec (some y)).ofLp (some y) + c * inner ℂ (decompDiff Y) (colVec (some y)) = _
    rw [show (colVec (some y)).ofLp (some y) = 0 from hdiag y, zero_add]
  have hinner : inner ℂ (decompDiff Y) vouter =
      inner ℂ (decompDiff Y) Mrow + c * inner ℂ (decompDiffTwo Y) M := by
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type_right]
    simp_rw [RCLike.inner_apply']
    have hterm (d₂ : Option Y) :
        starRingEnd ℂ ((decompDiff Y).ofLp d₂) * vouter.ofLp d₂ =
          starRingEnd ℂ ((decompDiff Y).ofLp d₂) * Mrow.ofLp d₂ +
            c * ∑ d₁ : Option Y,
              starRingEnd ℂ ((decompDiffTwo Y).ofLp (d₁, d₂)) * M.ofLp (d₁, d₂) := by
      have hv : vouter.ofLp d₂ = Mrow.ofLp d₂ + c * inner ℂ (decompDiff Y) (colVec d₂) := by
        change (localDecomp Y (colVec d₂)).ofLp (some y) = _
        rw [localDecomp_apply_some_eq]
      rw [hv, mul_add, mul_left_comm (starRingEnd ℂ ((decompDiff Y).ofLp d₂)) c]
      congr 1
      congr 1
      rw [PiLp.inner_apply, mul_sum]
      refine sum_congr rfl fun d₁ _ => ?_
      simp only [RCLike.inner_apply', decompDiffTwo, map_mul]
      ring
    simp_rw [hterm, sum_add_distrib, ← mul_sum]
  rw [hslot2, localDecomp_apply_some_eq, hv0, hinner]
  ring

private theorem sum_norm_sq_inner_decompDiff_le
    (f : Y → EuclideanSpace ℂ (Option Y)) {B : ℝ} (hsum : ∑ y : Y, ‖f y‖ ^ 2 ≤ B) :
    let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
    ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (f y)‖ ^ 2 ≤ (2 / (Fintype.card Y : ℝ)) * B := by
  intro c
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sq : ‖c‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hcard.le]
  calc
    ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (f y)‖ ^ 2
        ≤ ∑ y : Y, (2 / (Fintype.card Y : ℝ)) * ‖f y‖ ^ 2 := sum_le_sum fun y _ => by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (decompDiff Y) (f y)
      rw [norm_mul, mul_pow, hc_sq]
      calc
        (Fintype.card Y : ℝ)⁻¹ * ‖inner ℂ (decompDiff Y) (f y)‖ ^ 2
            ≤ (Fintype.card Y : ℝ)⁻¹ * (‖decompDiff Y‖ * ‖f y‖) ^ 2 := by gcongr
        _ = (2 / (Fintype.card Y : ℝ)) * ‖f y‖ ^ 2 := by
          rw [mul_pow, norm_sq_decompDiff Y]
          ring
    _ = (2 / (Fintype.card Y : ℝ)) * ∑ y : Y, ‖f y‖ ^ 2 := (mul_sum ..).symm
    _ ≤ (2 / (Fintype.card Y : ℝ)) * B := mul_le_mul_of_nonneg_left hsum (by positivity)

private theorem norm_sq_decompSlotTwo_diag_le
    (M : EuclideanSpace ℂ (Option Y × Option Y)) :
    let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
    ∑ y : Y,
        ‖c * inner ℂ (decompDiff Y) (WithLp.toLp 2 fun d₁ => M.ofLp (d₁, some y)) +
          c * inner ℂ (decompDiff Y) (WithLp.toLp 2 fun d₂ => M.ofLp (some y, d₂)) +
          (c * c) * inner ℂ (decompDiffTwo Y) M‖ ^ 2 ≤
      (24 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 := by
  intro c
  let col (y : Y) : EuclideanSpace ℂ (Option Y) := WithLp.toLp 2 fun d₁ => M.ofLp (d₁, some y)
  let row (y : Y) : EuclideanSpace ℂ (Option Y) := WithLp.toLp 2 fun d₂ => M.ofLp (some y, d₂)
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sq : ‖c‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hcard.le]
  have hcol : ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (col y)‖ ^ 2 ≤
      (2 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 :=
    sum_norm_sq_inner_decompDiff_le col (by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type_right, Fintype.sum_option]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
  have hrow : ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (row y)‖ ^ 2 ≤
      (2 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 :=
    sum_norm_sq_inner_decompDiff_le row (by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type, Fintype.sum_option]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
  have htwo : ∑ _y : Y, ‖(c * c) * inner ℂ (decompDiffTwo Y) M‖ ^ 2 ≤
      (4 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (decompDiffTwo Y) M
    rw [sum_const, card_univ, nsmul_eq_mul, norm_mul, norm_mul, mul_pow, mul_pow, hc_sq]
    calc
      (Fintype.card Y : ℝ) *
          ((Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ * ‖inner ℂ (decompDiffTwo Y) M‖ ^ 2)
          ≤ (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
              (‖decompDiffTwo Y‖ * ‖M‖) ^ 2) := by gcongr
      _ = (4 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 := by
        rw [mul_pow, norm_sq_decompDiffTwo Y]
        field_simp [hcard.ne']
  have htri3 (z₁ z₂ z₃ : ℂ) : ‖z₁ + z₂ + z₃‖ ^ 2 ≤ 3 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le (z₁ + z₂) z₃).trans (add_le_add (norm_add_le z₁ z₂) le_rfl)) 2
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₃‖ - ‖z₁‖)]
  calc
    ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (col y) + c * inner ℂ (decompDiff Y) (row y) +
        (c * c) * inner ℂ (decompDiffTwo Y) M‖ ^ 2
        ≤ 3 * (∑ y : Y, ‖c * inner ℂ (decompDiff Y) (col y)‖ ^ 2 +
            ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (row y)‖ ^ 2 +
            ∑ _y : Y, ‖(c * c) * inner ℂ (decompDiffTwo Y) M‖ ^ 2) := by
          rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
          exact sum_le_sum fun y _ => htri3 _ _ _
    _ ≤ 3 * ((2 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 +
          (2 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 + (4 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2) := by
      gcongr
    _ = (24 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 := by ring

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
private theorem sum_hitColl_fiber_eq_diag
    {x₁ x₂ : ι} (h12 : x₁ ≠ x₂) (φ : JointState ι Y W)
    (a : ι × Y × W) (Drest : {j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y) :
    (∑ p : Option Y × Option Y,
        if a = a ∧ ∃ y : Y,
            ((slotTwoEquiv h12).symm (Drest, p)) x₁ = some y ∧
            ((slotTwoEquiv h12).symm (Drest, p)) x₂ = some y then
          ‖(decompSlot x₂ (decompSlot x₁ φ)).ofLp
            (a, (slotTwoEquiv h12).symm (Drest, p))‖ ^ 2 else 0) =
      ∑ y : Y, ‖(decompSlot x₂ (decompSlot x₁ φ)).ofLp
        (a, toD2 x₁ x₂ Drest (some y) (some y))‖ ^ 2 := by
  have hx1 (d₁ d₂ : Option Y) : ((slotTwoEquiv h12).symm (Drest, (d₁, d₂))) x₁ = d₁ := by
    change toD2 x₁ x₂ Drest d₁ d₂ x₁ = d₁
    simp only [toD2, ↓reduceDIte]
  have hx2 (d₁ d₂ : Option Y) : ((slotTwoEquiv h12).symm (Drest, (d₁, d₂))) x₂ = d₂ := by
    change toD2 x₁ x₂ Drest d₁ d₂ x₂ = d₂
    simp only [toD2, h12.symm, ↓reduceDIte]
  rw [Fintype.sum_prod_type, Fintype.sum_option,
    sum_eq_zero fun d₂ _ => by
      simp only [hx1, reduceCtorEq, false_and, exists_false, and_false, ↓reduceIte],
    zero_add]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_option, show (if a = a ∧ ∃ y' : Y,
      ((slotTwoEquiv h12).symm (Drest, (some y, none))) x₁ = some y' ∧
      ((slotTwoEquiv h12).symm (Drest, (some y, none))) x₂ = some y' then
      ‖(decompSlot x₂ (decompSlot x₁ φ)).ofLp
        (a, (slotTwoEquiv h12).symm (Drest, (some y, none)))‖ ^ 2 else 0) = 0 by
      simp only [hx2, reduceCtorEq, and_false, exists_false, ↓reduceIte],
    zero_add, sum_eq_single y]
  · simp only [hx1, hx2, Option.some.injEq, exists_eq', and_self, ↓reduceIte]
    rfl
  · intro y' _ hy'
    simp only [hx1, hx2, Option.some.injEq, exists_eq_left', hy', and_false, ↓reduceIte]
  · intro hy
    exact absurd (mem_univ y) hy

open Classical in
private theorem norm_sq_hitColl_slice_le
    (outX₁ outX₂ : ι × Y × W → ι) (φ : JointState ι Y W)
    (hgood : ∀ a D, BadColl D → φ.ofLp (a, D) = 0) (a : ι × Y × W) :
    ‖projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ)‖ ^ 2 ≤
      (24 / (Fintype.card Y : ℝ)) * ∑ D : OracleDB ι Y, ‖φ.ofLp (a, D)‖ ^ 2 := by
  by_cases h12 : outX₁ a = outX₂ a
  · have hzero : projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ) = 0 := by
      ext ⟨a', D⟩
      have hnot : ¬ (a' = a ∧ HitColl outX₁ outX₂ (a', D)) := fun ⟨ha, hne, _⟩ => hne (ha ▸ h12)
      simp only [projOutcomes_apply, hnot, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    rw [hzero, norm_zero, zero_pow two_ne_zero]
    positivity
  · let x₁ := outX₁ a
    let x₂ := outX₂ a
    have hne : x₁ ≠ x₂ := h12
    let P : (ι × Y × W) × OracleDB ι Y → Prop :=
      fun p => p.1 = a ∧ ∃ y : Y, p.2 x₁ = some y ∧ p.2 x₂ = some y
    have hproj_eq :
        projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ) =
          projOutcomes P (decompAll φ) := by
      ext ⟨a', D⟩
      rw [projOutcomes_apply, projOutcomes_apply]
      by_cases ha : a' = a
      · subst ha
        simp only [HitColl, P, h12, ne_eq, not_false_eq_true, true_and, x₁, x₂]
      · simp only [P, ha, false_and, ↓reduceIte]
    let Srest : Finset ι := ((univ : Finset ι).erase x₁).erase x₂
    have hinv : ∀ z ∈ Srest.toList, ∀ a' D d, P (a', Function.update D z d) ↔ P (a', D) := by
      intro z hz a' D d
      rw [Finset.mem_toList] at hz
      have hz2 : z ≠ x₂ := (mem_erase.mp hz).1
      have hz1 : z ≠ x₁ := (mem_erase.mp (mem_erase.mp hz).2).1
      simp only [P, Function.update_of_ne hz1.symm, Function.update_of_ne hz2.symm]
    rw [hproj_eq, decompAll_eq_decompRestTwo_comp hne,
      decompList_comm_projOutcomes Srest.toList P hinv, LinearIsometryEquiv.norm_map,
      norm_projOutcomes_sq, measureProb, sum_filter, Fintype.sum_prod_type, sum_eq_single a
        (fun a' _ ha' => sum_eq_zero fun D _ => by simp only [ha', false_and, ↓reduceIte])
        (fun h' => absurd (mem_univ a) h'),
      ← (slotTwoEquiv hne).symm.sum_comp, Fintype.sum_prod_type]
    conv_rhs => rw [← (slotTwoEquiv hne).symm.sum_comp, Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun Drest _ => ?_
    let M : EuclideanSpace ℂ (Option Y × Option Y) :=
      WithLp.toLp 2 fun p => φ.ofLp (a, toD2 x₁ x₂ Drest p.1 p.2)
    have hdiag : ∀ y : Y, φ.ofLp (a, toD2 x₁ x₂ Drest (some y) (some y)) = 0 := fun y =>
      hgood a _ ⟨x₁, x₂, hne, y, by simp only [toD2, ↓reduceDIte],
        by simp only [toD2, hne.symm, ↓reduceDIte]⟩
    rw [sum_hitColl_fiber_eq_diag hne φ a Drest,
      show (∑ p : Option Y × Option Y, ‖φ.ofLp (a, (slotTwoEquiv hne).symm (Drest, p))‖ ^ 2) =
        ‖M‖ ^ 2 from (EuclideanSpace.norm_sq_eq M).symm]
    simp_rw [decompSlotTwo_apply_some_some hne Drest a φ hdiag]
    exact norm_sq_decompSlotTwo_diag_le M

open Classical in
private theorem norm_hitColl_decompAll_good_le
    (outX₁ outX₂ : ι × Y × W → ι) (φ : JointState ι Y W)
    (hgood : ∀ a D, BadColl D → φ.ofLp (a, D) = 0) :
    ‖projOutcomes (HitColl outX₁ outX₂) (decompAll φ)‖ ≤
      Real.sqrt (24 / (Fintype.card Y : ℝ)) * ‖φ‖ := by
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
    _ ≤ ∑ a : ι × Y × W, (24 / (Fintype.card Y : ℝ)) * ∑ D : OracleDB ι Y, ‖φ.ofLp (a, D)‖ ^ 2 :=
      sum_le_sum fun a _ => norm_sq_hitColl_slice_le outX₁ outX₂ φ hgood a
    _ = (24 / (Fintype.card Y : ℝ)) * ‖φ‖ ^ 2 := by
      rw [← mul_sum, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type (f := fun p : (ι × Y × W) × OracleDB ι Y => ‖φ.ofLp p‖ ^ 2)]

/-- **Zhandry's BHT QROM Collision-Resistance Bound**: for any `QromRange Y`, `q`-query
algorithm `A` (`‖A.init‖ ≤ 1`), and pair of index readouts `outX₁, outX₂`, the expected collision
probability `Pr[outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a)]` is at most
`6 * (q * √q + 2)² / |Y|`. -/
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
    (by positivity) (Real.sqrt_nonneg _) hbad (norm_hitColl_decompAll_good_le outX₁ outX₂)
  refine hres.trans_eq ?_
  have hq_eq : Real.sqrt (6 * (q : ℝ) / (Fintype.card Y : ℝ)) =
      Real.sqrt (q : ℝ) * Real.sqrt (6 / (Fintype.card Y : ℝ)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
    congr 1
    ring
  have h24_eq : Real.sqrt (24 / (Fintype.card Y : ℝ)) =
      2 * Real.sqrt (6 / (Fintype.card Y : ℝ)) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [hq_eq, h24_eq, ← mul_assoc, ← add_mul, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Cubic form of Zhandry's BHT QROM collision bound:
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

/-- Positive-query form (`1 ≤ q`) of Zhandry's BHT QROM collision bound:
`≤ 54 * q³ / |Y|`. -/
theorem qrom_collision_bound_pos
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX₁ outX₂ : ι × Y × W → ι) {q : ℕ} (hq : 1 ≤ q) :
    (𝔼 H : ι → Y,
      measureProb (A.runAt addStep H q)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) ≤
      54 * (q : ℝ) ^ 3 / (Fintype.card Y : ℝ) := by
  refine (qrom_collision_bound R A hinit outX₁ outX₂ q).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq1
  have hsq : ((q : ℝ) * Real.sqrt (q : ℝ) + 2) ^ 2 ≤ (3 * ((q : ℝ) * Real.sqrt (q : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)] at hsq
  nlinarith

/-- **BitString BHT QROM Collision Bound**: specialization of `qrom_collision_bound` to
`Y = BitString lam` using `bitStringQromRange lam`. -/
theorem qrom_collision_bitString_bound
    {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (lam : ℕ) (A : QuantumOracleAlg ι (BitString lam) W) (hinit : ‖A.init‖ ≤ 1)
    (outX₁ outX₂ : ι × BitString lam × W → ι) (q : ℕ) :
    (𝔼 H : ι → BitString lam,
      measureProb (A.runAt addStep H q)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) ≤
      6 * ((q : ℝ) * Real.sqrt (q : ℝ) + 2) ^ 2 / (2 : ℝ) ^ lam := by
  have h := qrom_collision_bound (bitStringQromRange lam) A hinit outX₁ outX₂ q
  rwa [show (Fintype.card (BitString lam) : ℝ) = (2 : ℝ) ^ lam by
    rw [Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat]] at h

/-- **Zhandry's BHT QROM Collision-Resistance Bound (`A.run` form)**: for any `QromRange Y` and
algorithm `A` with `‖A.init‖ ≤ 1` and `A.queries ≤ q`, the expected collision probability of
`A.run addStep H` is at most `6 * (q * √q + 2)² / |Y|`. -/
theorem qrom_collision_run_bound
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX₁ outX₂ : ι × Y × W → ι) (q : ℕ) (hq : A.queries ≤ q) :
    (𝔼 H : ι → Y,
      measureProb (A.run addStep H)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) ≤
      6 * ((q : ℝ) * Real.sqrt (q : ℝ) + 2) ^ 2 / (Fintype.card Y : ℝ) := by
  have hqr : (A.queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  refine (qrom_collision_bound R A hinit outX₁ outX₂ A.queries).trans ?_
  gcongr

/-- **Cubic BHT QROM Collision-Resistance Bound (`A.run` form)**: for any `QromRange Y` and
algorithm `A` with `‖A.init‖ ≤ 1` and `A.queries ≤ q`, the expected collision probability of
`A.run addStep H` is at most `(12 * q³ + 48) / |Y|`. -/
theorem qrom_collision_cubic_run_bound
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX₁ outX₂ : ι × Y × W → ι) (q : ℕ) (hq : A.queries ≤ q) :
    (𝔼 H : ι → Y,
      measureProb (A.run addStep H)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) ≤
      (12 * (q : ℝ) ^ 3 + 48) / (Fintype.card Y : ℝ) := by
  have hqr : (A.queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  refine (qrom_collision_bound_cubic R A hinit outX₁ outX₂ A.queries).trans ?_
  gcongr

/-- **BitString BHT QROM Collision Bound (`A.run` form)**: specialization of
`qrom_collision_run_bound` to `Y = BitString lam` for any algorithm `A` with `A.queries ≤ q`. -/
theorem qrom_collision_bitString_run_bound
    {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]
    (lam : ℕ) (A : QuantumOracleAlg ι (BitString lam) W) (hinit : ‖A.init‖ ≤ 1)
    (outX₁ outX₂ : ι × BitString lam × W → ι) (q : ℕ) (hq : A.queries ≤ q) :
    (𝔼 H : ι → BitString lam,
      measureProb (A.run addStep H)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) ≤
      6 * ((q : ℝ) * Real.sqrt (q : ℝ) + 2) ^ 2 / (2 : ℝ) ^ lam := by
  have hqr : (A.queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  refine (qrom_collision_bitString_bound lam A hinit outX₁ outX₂ A.queries).trans ?_
  gcongr

end Collision

/-! ### Non-Degenerate Finite Witnesses -/

-- Non-vacuous 1-query preimage witness over `ι = Fin 2`, `Y = BitString 6` (`|Y| = 64`),
-- `T = {0}`: exact zero-finding probability `1 / 64`, bounded by `(√6 + √2)² / 64 < 1`.
private example :
    let A : QuantumOracleAlg (Fin 2) (BitString 6) Unit :=
      { queries := 1, init := ket ((0 : Fin 2), (0 : BitString 6), ()),
        unitary := fun _ => LinearIsometry.id }
    let outX : Fin 2 × BitString 6 × Unit → Fin 2 := Prod.fst
    (𝔼 H : Fin 2 → BitString 6,
        measureProb (A.runAt addStep H 1)
          (univ.filter fun a => H (outX a) ∈ ({0} : Finset (BitString 6)))) = 1 / 64 ∧
      (1 / 64 : ℝ) ≤ ((1 : ℝ) * Real.sqrt (6 * 1) + Real.sqrt (2 * 1)) ^ 2 / (2 : ℝ) ^ 6 ∧
      ((1 : ℝ) * Real.sqrt (6 * 1) + Real.sqrt (2 * 1)) ^ 2 / (2 : ℝ) ^ 6 < 1 := by
  intro A outX
  have hlhs : (𝔼 H : Fin 2 → BitString 6,
      measureProb (A.runAt addStep H 1)
        (univ.filter fun a => H (outX a) ∈ ({0} : Finset (BitString 6)))) = 1 / 64 := by
    have hpt (H : Fin 2 → BitString 6) :
        measureProb (A.runAt addStep H 1)
            (univ.filter fun a => H (outX a) ∈ ({0} : Finset (BitString 6))) =
          if H 0 = 0 then (1 : ℝ) else 0 := by
      rw [show A.runAt addStep H 1 = ket ((0 : Fin 2), H 0, ()) by
        simp only [QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
          valueOracle_addStep_ket, zero_add], measureProb_ket]
      simp only [outX, mem_filter, mem_univ, mem_singleton, true_and]
    simp_rw [hpt]
    rw [Fin.expect_univ_cons]
    simp only [Fin.cons_zero, Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card, Cslib.BitString.card]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  have hbound :=
    qrom_preimage_bitString_bound 6 A (norm_ket _).le outX ({0} : Finset (BitString 6)) 1
  simp only [Nat.cast_one, card_singleton, hlhs] at hbound
  have h6 : Real.sqrt 6 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq : (Real.sqrt 6 + Real.sqrt 2) ^ 2 < 25 := by
    nlinarith [Real.sqrt_nonneg 6, Real.sqrt_nonneg 2]
  exact ⟨hlhs, hbound, by simp only [one_mul, mul_one]; linarith⟩

-- Non-vacuous 1-query collision witness over `ι = Fin 2`, `Y = BitString 6` (`|Y| = 64`):
-- exact collision probability `1 / 64`, bounded by `6 * (1 * √1 + 2)² / 64 = 54 / 64 < 1`.
private example :
    let A : QuantumOracleAlg (Fin 2) (BitString 6) Unit :=
      { queries := 1, init := ket ((0 : Fin 2), (0 : BitString 6), ()),
        unitary := fun _ => LinearIsometry.id }
    let outX₁ : Fin 2 × BitString 6 × Unit → Fin 2 := fun _ => 0
    let outX₂ : Fin 2 × BitString 6 × Unit → Fin 2 := fun _ => 1
    (𝔼 H : Fin 2 → BitString 6,
        measureProb (A.runAt addStep H 1)
          (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) = 1 / 64 ∧
      (1 / 64 : ℝ) ≤ 6 * ((1 : ℝ) * Real.sqrt (1 : ℝ) + 2) ^ 2 / (2 : ℝ) ^ 6 ∧
      6 * ((1 : ℝ) * Real.sqrt (1 : ℝ) + 2) ^ 2 / (2 : ℝ) ^ 6 < 1 := by
  intro A outX₁ outX₂
  have hlhs : (𝔼 H : Fin 2 → BitString 6,
      measureProb (A.runAt addStep H 1)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) = 1 / 64 := by
    have hpt (H : Fin 2 → BitString 6) :
        measureProb (A.runAt addStep H 1)
            (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a)) =
          if H 0 = H 1 then (1 : ℝ) else 0 := by
      rw [show A.runAt addStep H 1 = ket ((0 : Fin 2), H 0, ()) by
        simp only [QuantumOracleAlg.runAt, runValue, A, LinearIsometry.id_apply,
          valueOracle_addStep_ket, zero_add], measureProb_ket]
      simp only [outX₁, outX₂, mem_filter, mem_univ, show (0 : Fin 2) ≠ 1 by decide, ne_eq,
        not_false_eq_true, true_and]
    simp_rw [hpt]
    rw [Fintype.expect_apply_pair (F := fun a b : BitString 6 => if a = b then (1 : ℝ) else 0)
      (by decide : (0 : Fin 2) ≠ 1)]
    have hinner (a : BitString 6) : (𝔼 b : BitString 6, if a = b then (1 : ℝ) else 0) = 1 / 64 := by
      rw [Fintype.expect_eq_sum_div_card, Cslib.BitString.card]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
      norm_num
    simp_rw [hinner, Fintype.expect_const]
  have hbound := qrom_collision_bitString_bound 6 A (norm_ket _).le outX₁ outX₂ 1
  simp only [Nat.cast_one, hlhs] at hbound
  exact ⟨hlhs, hbound, by rw [Real.sqrt_one]; norm_num⟩

end Cslib.Crypto.QROM
